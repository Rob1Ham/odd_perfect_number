module

public import OddPerfect.FiveThirdsFiftyTwoCapacity
public import OddPerfect.FiveThirdsTwentyNineExponent
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime support of small witnesses with 53 dividing the length at 61

BRANCH_MAP: A1.
Closure: Transfer the finite outside-support exclusion to the original
two-residue-prime witness by accounting for all seven fixed primes.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem cofactor_exponent {v d q : ℕ} (decomp : d = 3^2*13^2*v)
    (hv : 0 < v) (outside : ¬q ∣ 3^2*13^2) : d.factorization q = v.factorization q := by
  rw [decomp, Nat.factorization_mul (by decide) hv.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd outside, zero_add]

/-- Removing the fixed components at 3 and 13 preserves the exponent at 61.
The cofactor has abundancy 65/61 and only 61 can be one modulo three. -/
theorem two_prime_witness_cofactor_at_sixty_one {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) :
    ∃ v : ℕ, d = 3^2*13^2*v ∧ 0 < v ∧ 61*sigma 1 v = 65*v ∧
      (∀ q ∈ v.primeFactors, q%3=1 → q=61) ∧ d.factorization 61 = v.factorization 61 := by
  obtain ⟨odd,square,_⟩ := FiveThirdsCofactor.witness_shape hd h
  obtain ⟨h3,h13,pair⟩ := five_thirds_two_prime_components odd square h hc
  obtain ⟨v,decomp,bal⟩ := (FiveThirdsCofactor.cohen_exact_components_iff hd).mp ⟨h,h3,h13⟩
  have hv : 0 < v := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at decomp
    omega
  have cop := (FiveThirdsCofactor.cofactor_shape hv bal).2.2.1
  refine ⟨v,decomp,hv,bal,?_,cofactor_exponent decomp hv (by decide)⟩
  intro q hq residue
  have hm : q ∈ d.primeFactors.filter (fun p => p%3=1) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      decomp ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _,hd.ne'⟩,residue⟩
  rw [pair] at hm
  rcases (show q=13 ∨ q=61 by simpa using hm) with rfl | eq
  · exact False.elim (((by decide : Nat.Prime 13).coprime_iff_not_dvd.mp
      (cop.coprime_dvd_left (by decide : 13 ∣ 2*3*5*13))) (Nat.dvd_of_mem_primeFactors hq))
  · exact eq

/-- The original witness and its cofactor have the same exponents away from
3 and 13. The four fixed cofactor primes leave at most four other prime bases
when the associated odd perfect number has at most eleven distinct primes. -/
theorem length_fifty_three_small_witness {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (len : 53 ∣ d.factorization 61+1) (small : (5*d).primeFactors.card ≤ 11) :
    ∃ v : ℕ, d = 3^2*13^2*v ∧ 0 < v ∧ 61*sigma 1 v = 65*v ∧
      (∀ q ∈ v.primeFactors, q%3=1 → q=61) ∧ 53 ∣ v.factorization 61+1 ∧
      ({61,107,2333,largeLength53Factor} : Finset ℕ) ⊆ v.primeFactors ∧
      (fiftyTwoOutside v).card ≤ 4 ∧ (29 ∣ v → 6 ≤ v.factorization 29) := by
  obtain ⟨v,decomp,hv,bal,only61,exponent61⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  obtain ⟨_,_,cop,d61⟩ := FiveThirdsCofactor.cofactor_shape hv bal
  have lenV : 53 ∣ v.factorization 61+1 := exponent61 ▸ len
  have outputs := length_fifty_three_outputs hv bal lenV
  let fixed : Finset ℕ := {61,107,2333,largeLength53Factor}
  have forced : fixed ⊆ v.primeFactors := by
    intro p hp
    simp only [fixed,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide,d61,hv.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide,
        (dvd_mul_of_dvd_left (dvd_mul_right 107 2333) _).trans outputs,hv.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num,
        (dvd_mul_of_dvd_left (dvd_mul_left 2333 107) _).trans outputs,hv.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨fifty_two_large_output_prime,
        (dvd_mul_left _ _).trans outputs,hv.ne'⟩
  refine ⟨v,decomp,hv,bal,only61,lenV,forced,?_,?_⟩
  · have dis := ((cop.pow_left 2).coprime_dvd_left
      (by decide : 5*(3^2*13^2) ∣ (2*3*5*13)^2)).disjoint_primeFactors
    rw [decomp, ← Nat.mul_assoc 5, Nat.primeFactors_mul (by decide) hv.ne',
      card_union_of_disjoint dis] at small
    have base : (5*(3^2*13^2):ℕ).primeFactors.card = 3 := by
      rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
        (by decide : Nat.Prime 5).primeFactors, Nat.prime_three.primeFactors,
        (by decide : Nat.Prime 13).primeFactors]
      decide
    have four : fixed.card = 4 := by decide
    change (v.primeFactors.filter (fun q => q ∉ fixed)).card ≤ 4
    rw [filter_notMem_eq_sdiff, card_sdiff_of_subset forced]
    omega
  · intro h29
    have gap := five_thirds_twenty_nine_exponent_gap hd h hc (decomp ▸ dvd_mul_of_dvd_right h29 _)
    rw [cofactor_exponent decomp hv (by decide : ¬29 ∣ 3^2*13^2)] at gap
    omega

end OddPerfect.FiveThirds
