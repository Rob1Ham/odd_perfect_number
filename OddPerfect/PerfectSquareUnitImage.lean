module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Unit products of the quadratic divisor sum modulo a prime power
BRANCH_MAP: ROOT. A rejecting square-tail modulus must meet the core,
its divisor sum, or six. This file supplies the local algebra. -/

public section
namespace OddPerfect.SquareTail.UnitImage

/-- The factor obtained after dividing the divisor sum of a prime square
by that square and substituting the inverse of its base. -/
@[expose] def factor {R : Type*} [CommRing R] (a : R) : R := 1+a+a^2

/-- The monoid of all finite products of factors evaluated at units. -/
@[expose] def values (R : Type*) [CommRing R] : Submonoid R :=
  Submonoid.closure {x | ∃ a : R, IsUnit a ∧ factor a=x}

theorem factor_mem {R : Type*} [CommRing R] {a : R} (u : IsUnit a) :
    factor a ∈ values R := Submonoid.subset_closure ⟨a,u,rfl⟩

/-- A nonzero input with nonsquare output exists at every prime greater than
three. Otherwise translation by three would preserve all squares. -/
theorem prime_field_nonsquare {p : ℕ} [Fact p.Prime] (lt : 3<p) :
    ∃ a : ZMod p, a≠0 ∧ ¬IsSquare (factor a) := by
  have nz (n : ℕ) (hn : 0<n) (small : n<p) : (n : ZMod p)≠0 :=
    fun z => small.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff ..).mp z))
  have two : (2 : ZMod p)≠0 := nz 2 (by decide) (by omega)
  have three : (3 : ZMod p)≠0 := nz 3 (by decide) lt
  by_contra! all
  have sq (x : ZMod p) : IsSquare (factor x) := by
    by_cases h : x=0
    · simp [h,factor]
    · exact all x h
  have translate (x : ZMod p) (hx : IsSquare x) : IsSquare (x+3) := by
    obtain ⟨b,rfl⟩ := hx
    obtain ⟨c,hc⟩ := sq ((b-1)/2)
    refine ⟨2*c,?_⟩
    calc b*b+3=4*factor ((b-1)/2) := by unfold factor; field_simp; ring
         _=(2*c)*(2*c) := by rw [hc]; ring
  have iter (n : ℕ) : IsSquare ((n : ZMod p)*3) := by
    induction n with
    | zero => simp
    | succ n ih => simpa [Nat.cast_succ,add_mul] using translate _ ih
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
  apply hz
  simpa [ZMod.natCast_zmod_val,three] using iter (z/3).val

private theorem inv_val_mem {R : Type*} [CommRing R] [Finite R] (S : Submonoid R) (x : Rˣ)
    (h : (x:R)∈S) : ((x⁻¹:Rˣ):R)∈S := by
  have pos := orderOf_pos x
  have eq : x^(orderOf x-1)=x⁻¹ := by
    apply (eq_inv_iff_mul_eq_one).mpr
    rw [←pow_succ,Nat.sub_add_cancel (by omega),pow_orderOf_eq_one]
  rw [←eq,Units.val_pow_eq_pow_val]
  exact S.pow_mem h _

private theorem square_in_values {R : Type*} [CommRing R] [Finite R] (u : Rˣ)
    (good : IsUnit (factor (u:R))) : (u:R)^2 ∈ values R := by
  let a : R := u
  let b : R := ↑(u⁻¹:Rˣ)
  have ab : a*b=1 := u.mul_inv
  have eq : factor a=a^2*factor b := by
    calc factor a = (a*b)^2+a*(a*b)+a^2 := by rw [ab]; simp [factor]
         _=a^2*factor b := by unfold factor; ring
  have den : IsUnit (factor b) := isUnit_of_mul_isUnit_right (eq ▸ good)
  have invmem := inv_val_mem (values R) den.unit (by
    rw [den.unit_spec]; exact factor_mem (u⁻¹).isUnit)
  have mem := (values R).mul_mem (factor_mem u.isUnit) invmem
  change factor a * _ ∈ _ at mem
  have cancel : factor b * (↑(den.unit⁻¹) : R)=1 := by simpa only [den.unit_spec] using den.unit.mul_inv
  rw [eq,mul_assoc,cancel,mul_one] at mem
  exact mem

private theorem cyclic_all {G : Type*} [CommGroup G] [IsCyclic G] (H : Subgroup G)
    (sq : ∀g : G,g^2∈H) {z : G} (hz : z∈H) (nz : ¬IsSquare z) (x : G) : x∈H := by
  obtain ⟨g,gen⟩ := IsCyclic.exists_generator (α:=G)
  obtain ⟨n,hn⟩ := gen z
  change g^n=z at hn
  rcases Int.even_or_odd n with ev|od
  · obtain ⟨k,hk⟩ := ev
    exact False.elim (nz ⟨g^k,by rw [←hn,hk,zpow_add]⟩)
  · obtain ⟨k,hk⟩ := od
    have eq : (g^2)^k*g=z := by
      rw [←hn,hk,zpow_add,zpow_one]
      rw [show (g^2)^k=g^(2*k) by rw [←zpow_natCast,←zpow_mul]; rfl]
    have gh := (H.mul_mem_cancel_left (H.zpow_mem (sq g) k)).mp (eq ▸ hz)
    obtain ⟨i,hi⟩ := gen x
    exact hi ▸ H.zpow_mem gh i

private theorem unit_iff_reduce {p k : ℕ} (hp : p.Prime) (hk : 0<k) (x : ZMod (p^k)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x ≠ 0 := by
  let _ : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have cast (n : ℕ) : IsUnit (n:ZMod (p^k)) ↔ ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) (n:ZMod (p^k)) ≠ 0 := by
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk,map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
  simpa only [ZMod.natCast_zmod_val] using cast x.val

/-- All units modulo a positive power of a prime exceeding three are finite
products of quadratic factors with unit input. -/
theorem prime_power_units {p k : ℕ} (hp : p.Prime) (big : 3<p) (hk : 0<k)
    (x : (ZMod (p^k))ˣ) : (x : ZMod (p^k)) ∈ values (ZMod (p^k)) := by
  let R := ZMod (p^k)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : IsCyclic Rˣ := ZMod.isCyclic_units_of_prime_pow p hp (by omega) k
  let red : R →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') _
  have test (v : R) : IsUnit v ↔ red v≠0 := unit_iff_reduce hp hk v
  have redF (v : R) : red (factor v)=factor (red v) := by simp [factor]
  let S := values R
  let H := S.units
  have subgroup (u : Rˣ) (h : (u:R)∈S) : u∈H := ⟨h,inv_val_mem S u h⟩
  have squares (u : Rˣ) : u^2∈H := by
    apply subgroup
    change (u:R)^2 ∈ values R
    by_cases good : IsUnit (factor (u:R))
    · exact square_in_values u good
    have bad : factor (red (u:R))=0 := by
      by_contra nz
      exact good ((test _).mpr (redF _ ▸ nz))
    have two : (2:ZMod p)≠0 := fun h => (show 2<p by omega).not_ge
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff ..).mp h))
    have un := (test _).mp u.isUnit
    have opposite : IsUnit (factor (-(u:R))) := by
      apply (test _).mpr
      rw [redF,map_neg]
      intro van
      have diff : (2:ZMod p)*red (u:R)=0 := by
        calc _=factor (red (u:R))-factor (-red (u:R)) := by unfold factor; ring
             _=0 := by rw [bad,van,sub_self]
      exact (mul_ne_zero two un) diff
    simpa only [Units.val_neg,neg_sq] using square_in_values (-u) opposite
  obtain ⟨a,az,na⟩ := prime_field_nonsquare (p:=p) big
  let b : R := (a.val : R)
  have rb : red b=a := by change red (a.val : R)=a; rw [map_natCast,ZMod.natCast_zmod_val]
  have bu : IsUnit b := (test b).mpr (rb ▸ az)
  have fa : factor a≠0 := fun h => na (by simp [h])
  have uf : IsUnit (factor b) := (test _).mpr (by rwa [redF,rb])
  have chosen := subgroup uf.unit (by rw [uf.unit_spec]; exact factor_mem bu)
  have nonsq : ¬IsSquare uf.unit := by
    rintro ⟨t,ht⟩
    apply na
    refine ⟨red (t:R),?_⟩
    have eq := congrArg (fun v : Rˣ => red (v:R)) ht
    change red (uf.unit:R)=red ((t:R)*(t:R)) at eq
    rwa [uf.unit_spec,redF,rb,map_mul] at eq
  exact S.val_mem_of_mem_units (cyclic_all H squares chosen nonsq x)

private theorem values_map {R S : Type*} [CommRing R] [CommRing S] (e : R→+*S)
    {x : R} (hx : x∈values R) : e x∈values S := by
  apply Submonoid.closure_induction (motive:=fun r _ => e r∈values S) _ _ _ hx
  · rintro _ ⟨a,ha,rfl⟩
    simpa [factor] using factor_mem (ha.map e)
  · simp
  · intro x y _ _ a b
    simpa using (values S).mul_mem a b

private theorem values_pair {R S : Type*} [CommRing R] [CommRing S] {x : R} {y : S}
    (hx : x∈values R) (hy : y∈values S) : (x,y)∈values (R×S) := by
  have left : (x,(1:S)) ∈ values (R×S) := by
    apply Submonoid.closure_induction (motive:=fun t _ => (t,(1:S))∈values (R×S)) _ _ _ hx
    · rintro _ ⟨a,ha,rfl⟩
      have := factor_mem (Prod.isUnit_iff.mpr ⟨ha,isUnit_neg_one⟩ : IsUnit (a,(-1:S)))
      convert this using 1
      ext <;> simp [factor]
    · exact (values (R×S)).one_mem
    · intro x y _ _ a b
      simpa only [Prod.mk_mul_mk,one_mul] using (values (R×S)).mul_mem a b
  have right : ((1:R),y) ∈ values (R×S) := by
    apply Submonoid.closure_induction (motive:=fun t _ => ((1:R),t)∈values (R×S)) _ _ _ hy
    · rintro _ ⟨a,ha,rfl⟩
      have := factor_mem (Prod.isUnit_iff.mpr ⟨isUnit_neg_one,ha⟩ : IsUnit ((-1:R),a))
      convert this using 1
      ext <;> simp [factor]
    · exact (values (R×S)).one_mem
    · intro x y _ _ a b
      simpa only [Prod.mk_mul_mk,one_mul] using (values (R×S)).mul_mem a b
  simpa only [Prod.mk_mul_mk,mul_one,one_mul] using (values (R×S)).mul_mem left right

/-- Every unit is generated simultaneously at all prime powers of a positive
modulus coprime to six. In the CRT factors the input minus one is neutral. -/
theorem all_units (m : ℕ) (hm : 0<m) (cop : m.Coprime 6)
    (x : ZMod m) (hx : IsUnit x) : x∈values (ZMod m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    rw [Subsingleton.elim x (1:ZMod 1)]
    exact (values _).one_mem
  | prime_pow p k prime kp =>
    have pc := cop.coprime_dvd_left (dvd_pow_self p kp.ne')
    have big : 3<p := by
      by_contra! bound
      have lo := prime.two_le
      rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
      · exact (by decide : ¬Nat.Coprime 2 6) pc
      · exact (by decide : ¬Nat.Coprime 3 6) pc
    obtain ⟨v,rfl⟩ := hx
    exact prime_power_units prime big kp v
  | coprime a b a1 b1 ab ia ib =>
    let e := ZMod.chineseRemainder ab
    obtain ⟨ha,hb⟩ := Prod.isUnit_iff.mp (hx.map e)
    have l := ia (by omega) (cop.coprime_dvd_left (dvd_mul_right _ _)) _ ha
    have r := ib (by omega) (cop.coprime_dvd_left (dvd_mul_left _ _)) _ hb
    have product : e x∈values (ZMod a × ZMod b) := values_pair l r
    simpa using values_map e.symm.toRingHom product

end OddPerfect.SquareTail.UnitImage

#print axioms OddPerfect.SquareTail.UnitImage.prime_field_nonsquare
#print axioms OddPerfect.SquareTail.UnitImage.prime_power_units
#print axioms OddPerfect.SquareTail.UnitImage.all_units
