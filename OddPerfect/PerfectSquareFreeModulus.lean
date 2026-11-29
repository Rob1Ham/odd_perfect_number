module

public import OddPerfect.PerfectSquareUnitImage
public import OddPerfect.PerfectSquareResidueTransfer
import all OddPerfect.PerfectSquareLocalModulus
import all OddPerfect.SquareCompletion
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Algebra.Order.Ring.Abs

/-! # Congruent odd square tails with arbitrarily large bases
BRANCH_MAP: ROOT. No modulus coprime to six times the core and its divisor
sum rejects that core. The constructed tails have distinct genuine primes
above any prescribed bound. -/

public section
namespace OddPerfect.SquareTail
open ArithmeticFunction Finset

private theorem merge_tails {C u v : ℕ} (t : LocalSquareTail C u) (s : LocalSquareTail (C*u) v) :
    LocalSquareTail C (u*v) := by
  obtain ⟨up,cu,us⟩ := t
  obtain ⟨vp,both,vs⟩ := s
  obtain ⟨cv,uv⟩ := Nat.coprime_mul_iff_left.mp both
  refine ⟨Nat.mul_pos up vp,Nat.coprime_mul_iff_right.mpr ⟨cu,cv⟩,?_⟩
  intro p hp
  rw [Nat.primeFactors_mul up.ne' vp.ne'] at hp
  rw [Nat.factorization_mul up.ne' vp.ne',Finsupp.add_apply]
  rcases mem_union.mp hp with hu|hv
  · have no : ¬p∣v := (Nat.prime_of_mem_primeFactors hu).coprime_iff_not_dvd.mp
        (uv.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hu))
    rw [us p hu,Nat.factorization_eq_zero_of_not_dvd no,add_zero]
  · have no : ¬p∣u := (Nat.prime_of_mem_primeFactors hv).coprime_iff_not_dvd.mp
        (uv.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hv)).symm
    rw [vs p hv,Nat.factorization_eq_zero_of_not_dvd no,zero_add]

private theorem realize_values {m : ℕ} (hm : 0<m) {y : ZMod m} (hy : y∈UnitImage.values (ZMod m)) :
    ∀ C : ℕ, 0<C → ∀ B : ℕ, ∃ u : ℕ, LocalSquareTail C u ∧ Odd u ∧
      (∀ p∈u.primeFactors, B<p) ∧ (sigma 1 u : ZMod m)=y*(u:ZMod m) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  induction hy using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a,ua,rfl⟩ := hx
    intro C cp B
    let w := ua.unit⁻¹
    let b := (w : ZMod m).val
    have bw : b.Coprime m := ZMod.val_coe_unit_coprime w
    obtain ⟨p,big,prime,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (max 2 (max C B)) hm.ne' bw
    have lt := (le_max_right 2 (max C B)).trans_lt big
    have h2 := (le_max_left 2 (max C B)).trans_lt big
    have pc : ¬p∣C := fun d => ((le_max_left C B).trans_lt lt).not_ge (Nat.le_of_dvd cp d)
    have pe : (p:ZMod m)=(w:ZMod m) := by
      rw [(ZMod.natCast_eq_natCast_iff p b m).mpr eq]
      exact ZMod.natCast_zmod_val _
    have ap : a*(p:ZMod m)=1 := by
      rw [pe,←ua.unit_spec]
      exact ua.unit.mul_inv
    refine ⟨p^2,⟨pow_pos prime.pos 2,(prime.coprime_iff_not_dvd.mpr pc).symm.pow_right 2,?_⟩,
      (prime.odd_of_ne_two (by omega)).pow,?_,?_⟩
    · intro q hq
      rw [Nat.primeFactors_prime_pow (by decide : 2≠0) prime,mem_singleton] at hq
      subst q
      rw [prime.factorization_pow,Finsupp.single_eq_same]
    · intro q hq
      rw [Nat.primeFactors_prime_pow (by decide : 2≠0) prime,mem_singleton] at hq
      subst q
      exact (le_max_right C B).trans_lt lt
    · rw [sigma_one_apply_prime_pow prime]
      simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
      calc 1+(p:ZMod m)+p^2=(a*p)^2+(a*p)*p+p^2 := by rw [ap]; ring
           _=UnitImage.factor a*(p:ZMod m)^2 := by unfold UnitImage.factor; ring
  | one =>
    intro C _ B
    exact ⟨1,⟨by decide,by simp,by simp⟩,by decide,by simp,by simp⟩
  | mul x y _ _ ix iy =>
    intro C cp B
    obtain ⟨u,tu,ou,bu,eu⟩ := ix C cp B
    obtain ⟨v,tv,ov,bv,ev⟩ := iy (C*u) (Nat.mul_pos cp tu.1) B
    obtain ⟨_,uv⟩ := Nat.coprime_mul_iff_left.mp tv.2.1
    refine ⟨u*v,merge_tails tu tv,ou.mul ov,?_,?_⟩
    · intro p hp
      rw [Nat.primeFactors_mul tu.1.ne' tv.1.ne'] at hp
      exact (mem_union.mp hp).elim (bu p) (bv p)
    · rw [isMultiplicative_sigma.map_mul_of_coprime uv,Nat.cast_mul,eu,ev,Nat.cast_mul]
      ring

/-- Every unit index modulo a modulus coprime to six is attained by a product
of distinct odd prime squares above any bound and coprime to a prescribed core. -/
theorem exists_large_square_tail_of_unit_target {m C t : ℕ} (hm : 0<m) (hc : 0<C)
    (six : m.Coprime 6) (unit : t.Coprime m) (B : ℕ) :
    ∃ u : ℕ, LocalSquareTail C u ∧ Odd u ∧ u.Coprime m ∧ (∀p∈u.primeFactors,B<p) ∧
      sigma 1 u ≡ t*u [MOD m] := by
  have y := UnitImage.all_units m hm six (t:ZMod m) ((ZMod.isUnit_iff_coprime _ _).mpr unit)
  obtain ⟨u,tu,ou,big,eq⟩ := realize_values hm y (C*m) (Nat.mul_pos hc hm) B
  obtain ⟨cu,mu⟩ := Nat.coprime_mul_iff_left.mp tu.2.1
  exact ⟨u,⟨tu.1,cu,tu.2.2⟩,ou,mu.symm,big,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)⟩

/-- A modulus coprime to six, the odd core, and its divisor sum always passes,
even when every prime of the actual square tail must exceed a prescribed bound. -/
theorem exists_large_passing_tail_of_coprime {m C : ℕ} (hm : 0<m) (co : Odd C)
    (cop : m.Coprime (6*C*sigma 1 C)) (B : ℕ) :
    ∃ u : ℕ, LocalSquareTail C u ∧ Odd (C*u) ∧ (∀p∈u.primeFactors,B<p) ∧
      sigma 1 (C*u) ≡ 2*(C*u) [MOD m] := by
  have cp : 0<C := Nat.pos_of_ne_zero (fun z => by subst C; simp at co)
  obtain ⟨first,ss⟩ := Nat.coprime_mul_iff_right.mp cop
  obtain ⟨six,cc⟩ := Nat.coprime_mul_iff_right.mp first
  have tw := six.coprime_dvd_right (by decide : 2∣6)
  let numerator := ((ZMod.isUnit_iff_coprime (2*C) m).mpr (tw.mul_right cc).symm).unit
  let denominator := ((ZMod.isUnit_iff_coprime (sigma 1 C) m).mpr ss.symm).unit
  let y := numerator*denominator⁻¹
  have hs : (denominator:ZMod m)=(sigma 1 C:ℕ) := IsUnit.unit_spec _
  have hn : (numerator:ZMod m)=((2*C:ℕ):ZMod m) := IsUnit.unit_spec _
  have index := UnitImage.all_units m hm six (y:ZMod m) y.isUnit
  obtain ⟨u,tu,odd,large,eq⟩ := realize_values hm index C cp B
  refine ⟨u,tu,co.mul odd,large,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime tu.2.1,Nat.cast_mul,eq,←hs]
  change (denominator:ZMod m)*((numerator:ZMod m)*((denominator⁻¹:_) : ZMod m)*(u:ZMod m))=_
  calc _=(numerator:ZMod m)*((denominator:ZMod m)*(↑(denominator⁻¹):ZMod m))*(u:ZMod m) := by ring
       _=((2*C:ℕ):ZMod m)*u := by rw [denominator.mul_inv,mul_one,hn]
       _=((2*(C*u):ℕ):ZMod m) := by push_cast; ring

/-- Every positive modulus rejecting an odd core has a prime factor in
common with six times the core times its divisor sum. -/
theorem rejecting_modulus_not_coprime {m C : ℕ} (hm : 0<m) (co : Odd C)
    (reject : ¬HasOddLocalSquareTail m C) : ¬ m.Coprime (6*C*sigma 1 C) := by
  intro free
  obtain ⟨u,tail,odd,_,pass⟩ := exists_large_passing_tail_of_coprime hm co free 0
  exact reject ⟨u,tail,odd,pass⟩

end OddPerfect.SquareTail

#print axioms OddPerfect.SquareTail.exists_large_square_tail_of_unit_target
#print axioms OddPerfect.SquareTail.exists_large_passing_tail_of_coprime
#print axioms OddPerfect.SquareTail.rejecting_modulus_not_coprime
