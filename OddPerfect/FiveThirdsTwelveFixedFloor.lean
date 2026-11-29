module

public import OddPerfect.FiveThirdsFortyOneThreeLarge
import all OddPerfect.FiveThirdsFortyOneThreeLarge

/-!
# Lower bounds on the remaining primes after fixing small components

BRANCH_MAP: A1. Every component has exponent at least four in this cofactor.
If the fixed fourth powers and the fourth power at a trial cutoff already
exceed 65/61, each additional prime must exceed that cutoff.
-/

public section
namespace OddPerfect.FiveThirds.TwelveFixedFloor
open ArithmeticFunction Finset

/-- A fixed set of prime factors bounds the least possible size of an
additional prime through a rational fourth-power comparison. -/
theorem additional_prime_gt_of_fourth_powers {v q cutoff : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v = 65*v) (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61)
    (S : Finset ℕ) (fixed : S ⊆ v.primeFactors) (hq : q ∈ v.primeFactors) (away : q ∉ S)
    (excess : (65/61 : ℚ) < componentAbundancy cutoff 4 * S.prod (fun p => componentAbundancy p 4)) :
    cutoff < q := by
  by_contra! small
  let actual := fun p => componentAbundancy p (v.factorization p)
  have sub : insert q S ⊆ v.primeFactors := insert_subset hq fixed
  have ordered : componentAbundancy cutoff 4 * S.prod (fun p => componentAbundancy p 4) ≤
      (insert q S).prod (fun p => componentAbundancy p 4) := by
    rw [prod_insert away]
    exact mul_le_mul_of_nonneg_right
      (componentAbundancy_antitone (Nat.prime_of_mem_primeFactors hq).pos small 4)
      (prod_nonneg (fun p _ => zero_le_one.trans (one_le_componentAbundancy p 4)))
  have lower := FortyOneThreeLarge.floor_product (insert q S) (fun _ => 4) sub
    (fun p hp => FortyOneThreeLarge.four_le hv h hs (sub hp))
  have full := prod_le_prod_of_subset_of_one_le₀ (f:=actual) sub
    (fun p _ => zero_le_one.trans (one_le_componentAbundancy p _))
    (fun p _ _ => one_le_componentAbundancy p _)
  exact excess.not_ge (ordered.trans (lower.trans (full.trans (FortyOneThreeLarge.exact_product hv h).ge)))

private theorem mem61 {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v) : 61 ∈ v.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv h).2.2.2, hv.ne'⟩

/-- Once 61, 41, 47 and 2063 are fixed, a further prime exceeds 3327. -/
theorem four_base_floor {v q : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61)
    (h41 : 41 ∈ v.primeFactors) (h47 : 47 ∈ v.primeFactors) (h2063 : 2063 ∈ v.primeFactors)
    (hq : q ∈ v.primeFactors) (away : q ∉ ({61,41,47,2063} : Finset ℕ)) : 3327 < q :=
  additional_prime_gt_of_fourth_powers hv h hs {61,41,47,2063}
    (insert_subset (mem61 hv h) (insert_subset h41 (insert_subset h47 (singleton_subset_iff.mpr h2063))))
    hq away (by decide +kernel)

/-- Once 3329 is also fixed, every additional cofactor prime exceeds a million. -/
theorem five_base_floor {v q : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61)
    (h41 : 41 ∈ v.primeFactors) (h47 : 47 ∈ v.primeFactors)
    (h2063 : 2063 ∈ v.primeFactors) (h3329 : 3329 ∈ v.primeFactors)
    (hq : q ∈ v.primeFactors) (away : q ∉ ({61,41,47,2063,3329} : Finset ℕ)) : 10^6 < q :=
  additional_prime_gt_of_fourth_powers hv h hs {61,41,47,2063,3329}
    (insert_subset (mem61 hv h) (insert_subset h41 (insert_subset h47
      (insert_subset h2063 (singleton_subset_iff.mpr h3329))))) hq away (by decide +kernel)

end OddPerfect.FiveThirds.TwelveFixedFloor
