module

public import OddPerfect.FiveThirdsInertAscent
public import OddPerfect.FiveThirdsInertBalance
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import all OddPerfect.FiveThirdsSixtyOneFourLarge

/-!
# Inert fifth-block factors force distinct simple factors of the three-component

BRANCH_MAP: ROOT. Closure argument: exclude the family with even multiplicity
at every inert prime of A=σ(3ᴱ) and an odd-multiplicity inert prime other than
5 in Φ₅(p), with both E and F unrestricted.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- The nonexceptional inert fifth-block primes occurring with odd multiplicity. -/
@[expose] def inertFifthSeeds (p : ℕ) : Finset ℕ :=
  (geometricBlock p 5).primeFactors.filter fun q =>
    q≠5 ∧ q%3=2 ∧ Odd ((geometricBlock p 5).factorization q)

/-- Inert primes occurring exactly once in the three-component sum and absent
from the length of the high supplier. -/
@[expose] def inertThreeTerminals (N p : ℕ) : Finset ℕ :=
  (sigma 1 (3^N.factorization 3)).primeFactors.filter fun t =>
    5<t ∧ t%3=2 ∧ (sigma 1 (3^N.factorization 3)).factorization t=1 ∧
      (N.factorization p+1).factorization t=0

private theorem block_five (p : ℕ) : geometricBlock p 5=p^4+p^3+p^2+p+1 := by
  simp [geometricBlock,sum_range_succ]
  ring

private theorem seed_order {p q : ℕ} (mem : q∈inertFifthSeeds p) :
    orderOf (p:ZMod q)=5 ∧ 5<q ∧ (p:ZMod q)≠1 := by
  obtain ⟨hm,ne,_,_⟩ := mem_filter.mp mem
  exact inert_block_order (by decide : Nat.Prime 5) (Nat.prime_of_mem_primeFactors hm)
    (Nat.dvd_of_mem_primeFactors hm) (Or.inl ne)

private theorem mem_terminal {N p t : ℕ} (lo : 5<t) (res : t%3=2)
    (vA : (sigma 1 (3^N.factorization 3)).factorization t=1)
    (vL : (N.factorization p+1).factorization t=0) : t∈inertThreeTerminals N p := by
  have mem : t∈(sigma 1 (3^N.factorization 3)).primeFactors := Finsupp.mem_support_iff.mpr (by
    change (sigma 1 (3^N.factorization 3)).factorization t≠0
    omega)
  exact mem_filter.mpr ⟨mem,lo,res,vA,vL⟩

/-- An inert length divisor at which the supplier has nontrivial residue
forces a larger simple factor of σ(3ᴱ). At this terminal the order of p is an
inert prime divisor of F+1, and the terminal itself is absent from F+1. -/
theorem FiveThirdsSupplierChain.inert_length_terminal {N p r : ℕ} (c : FiveThirdsSupplierChain N p)
    (hr : r.Prime) (rlo : 5<r) (rmod : r%3=2) (dr : r∣N.factorization p+1)
    (ne : (p:ZMod r)≠1) :
    ∃ t∈inertThreeTerminals N p, r<t ∧ InertTrail p r t ∧
      ∃ d : ℕ, r≤d ∧ d.Prime ∧ d%3=2 ∧ d∣N.factorization p+1 ∧ orderOf (p:ZMod t)=d := by
  obtain ⟨d,t,rd,dp,dm,dd,tp,tm,dt,ord,out,odd,path⟩ :=
    inert_ascent_exit (Nat.succ_pos (N.factorization p)) (by have := c.p15; omega) hr rmod dr ne
  have tlo : 5<t := by omega
  obtain ⟨vA,vL⟩ := c.inert_block_terminal tp tlo tm dd odd out
  exact ⟨t,mem_terminal tlo tm vA vL,by omega,path,d,rd,dp,dm,dd,ord⟩

/-- Each fifth-block seed reaches a simple inert factor of the three-component
with the same starting prime along its unique chain of predecessors. -/
theorem FiveThirdsSupplierChain.inert_seed_terminal {N p q : ℕ} (c : FiveThirdsSupplierChain N p)
    (hq : q∈inertFifthSeeds p) : ∃ t∈inertThreeTerminals N p, InertTrail p q t := by
  obtain ⟨qm,_,qmod,odd⟩ := mem_filter.mp hq
  have prime := Nat.prime_of_mem_primeFactors qm
  obtain ⟨_,lo,ne⟩ := seed_order hq
  by_cases div : q∣N.factorization p+1
  · obtain ⟨t,tm,_,path,_⟩ := c.inert_length_terminal prime lo qmod div ne
    exact ⟨t,tm,path⟩
  · obtain ⟨vA,vL⟩ := c.inert_block_terminal prime lo qmod c.pLen odd div
    exact ⟨q,mem_terminal lo qmod vA vL,.root⟩

/-- Distinct inert seeds in Φ₅(p) require distinct simple inert factors of
σ(3ᴱ) outside the support of F+1. -/
theorem FiveThirdsSupplierChain.inert_seed_count {N p : ℕ} (c : FiveThirdsSupplierChain N p) :
    (inertFifthSeeds p).card≤(inertThreeTerminals N p).card := by
  classical
  choose! f mem path using fun q hq => c.inert_seed_terminal (q:=q) hq
  apply Finset.card_le_card_of_injOn f mem
  intro q hq u hu eq
  obtain ⟨oq,lq,_⟩ := seed_order hq
  obtain ⟨ou,lu,_⟩ := seed_order hu
  exact InertTrail.unique_root lq lu oq ou (path q hq) (eq ▸ path u hu)

/-- If every inert prime has even multiplicity in σ(3ᴱ), the same holds in
Φ₅(p) away from 5, without restrictions on either component exponent. -/
theorem FiveThirdsSupplierChain.inert_fifth_even {N p : ℕ} (c : FiveThirdsSupplierChain N p)
    (allEven : ∀ t : ℕ, t.Prime → t%3=2 → Even ((sigma 1 (3^N.factorization 3)).factorization t))
    {q : ℕ} (qp : q.Prime) (q5 : q≠5) (qm : q%3=2) :
    Even ((p^4+p^3+p^2+p+1).factorization q) := by
  by_contra odd
  rw [←block_five] at odd
  have ho := Nat.not_even_iff_odd.mp odd
  have val : (geometricBlock p 5).factorization q≠0 := by have := Nat.odd_iff.mp ho; omega
  have mem : q∈(geometricBlock p 5).primeFactors := Nat.mem_primeFactors.mpr
    ⟨qp,Nat.dvd_of_factorization_pos val,by rw [block_five]; omega⟩
  obtain ⟨t,tm,_⟩ := c.inert_seed_terminal (q:=q) (mem_filter.mpr ⟨mem,q5,qm,ho⟩)
  obtain ⟨td,_,res,one,_⟩ := mem_filter.mp tm
  have bad := allEven t (Nat.prime_of_mem_primeFactors td) res
  rw [one] at bad
  exact (by decide : ¬Even 1) bad

/-- Under the same even-multiplicity hypothesis, every inert prime divisor
above five of the supplier length divides p−1. -/
theorem FiveThirdsSupplierChain.inert_length_residue {N p r : ℕ} (c : FiveThirdsSupplierChain N p)
    (allEven : ∀ t : ℕ, t.Prime → t%3=2 → Even ((sigma 1 (3^N.factorization 3)).factorization t))
    (hr : r.Prime) (lo : 5<r) (rm : r%3=2) (dv : r∣N.factorization p+1) :
    (p:ZMod r)=1 := by
  by_contra ne
  obtain ⟨t,tm,_⟩ := c.inert_length_terminal hr lo rm dv ne
  obtain ⟨td,_,res,one,_⟩ := mem_filter.mp tm
  have bad := allEven t (Nat.prime_of_mem_primeFactors td) res
  rw [one] at bad
  exact (by decide : ¬Even 1) bad

/-- With exact five and at most two prime fourth powers, every high prime other
than three satisfies the fifth-block parity restriction. -/
theorem five_thirds_inert_fifth_even {N p : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1)
    (cap : (N.primeFactors.filter fun t => 4≤N.factorization t).card≤2)
    (pm : p∈N.primeFactors) (p3 : p≠3) (ph : 4≤N.factorization p)
    (allEven : ∀ t : ℕ, t.Prime → t%3=2 → Even ((sigma 1 (3^N.factorization 3)).factorization t))
    {q : ℕ} (qp : q.Prime) (q5 : q≠5) (qm : q%3=2) :
    Even ((p^4+p^3+p^2+p+1).factorization q) := by
  obtain ⟨b,c⟩ := exists_five_thirds_supplier_chain ho hN h5 cap
  have m : p∈(N.primeFactors.filter fun t => 4≤N.factorization t) := mem_filter.mpr ⟨pm,ph⟩
  rw [c.highs] at m
  have pb : p=b := mem_singleton.mp ((mem_insert.mp m).resolve_left p3)
  subst b
  exact c.inert_fifth_even allEven qp q5 qm

/-- Every inert prime above five dividing the three-component sum at an even
exponent lies in the residue class eleven modulo twelve. -/
theorem inert_three_sigma_mod_twelve {t E : ℕ} (ht : t.Prime) (lo : 5<t)
    (res : t%3=2) (ev : Even E) (dv : t∣sigma 1 (3^E)) : t%12=11 := by
  let : Fact t.Prime := ⟨ht⟩
  rw [sigma_one_apply_prime_pow Nat.prime_three] at dv
  have hz : (∑ j∈range (E+1),(3:ZMod t)^j)=0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ t).mpr dv
  have pw : (3:ZMod t)^(E+1)=1 := by
    apply sub_eq_zero.mp
    rw [←geom_sum_mul,hz,zero_mul]
  obtain ⟨k,hk⟩ := ev
  have sq : IsSquare (3:ZMod t) := by
    refine ⟨(3:ZMod t)^(k+1),?_⟩
    rw [←pow_add,show k+1+(k+1)=E+1+1 by omega,pow_succ,pw,one_mul]
  have n4 : t%4≠1 := by
    intro h4
    have sq3 := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=t) (q:=3) h4 (by decide)).mp sq
    have cast : (t:ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff t 2 3).mpr res
    rw [cast] at sq3
    exact (by decide : ¬IsSquare (2:ZMod 3)) sq3
  have parity := Nat.odd_iff.mp (ht.odd_of_ne_two (by omega))
  omega

theorem FiveThirdsSupplierChain.inert_terminal_mod_twelve {N p t : ℕ} (c : FiveThirdsSupplierChain N p)
    (hm : t∈inertThreeTerminals N p) : t%12=11 := by
  obtain ⟨mem,lo,res,_,_⟩ := mem_filter.mp hm
  exact inert_three_sigma_mod_twelve (Nat.prime_of_mem_primeFactors mem) lo res
    (even_away_five c.odd c.perfect c.five (by decide : 3≠5)) (Nat.dvd_of_mem_primeFactors mem)

end OddPerfect.FiveThirds
