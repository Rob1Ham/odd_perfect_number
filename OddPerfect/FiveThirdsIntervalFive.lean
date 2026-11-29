module

public import OddPerfect.FiveThirdsIntervalEnumeration
public import OddPerfect.FiveThirdsIntervalFiveTerminal

/-!
# The five remaining bases with least prime at least 59

BRANCH_MAP: A1.
Closure: Exclude this family at the seven-trillion cutoff.
-/

public section
namespace OddPerfect.FiveThirds
open SpoofBox IntervalCheck

private theorem run_frame (pick : ℕ → List (Ratio × Ratio)) (keep : List ℕ → Bool)
    (n p : ℕ) (lo hi : Ratio) (rev : List ℕ) :
    frameCheck pick keep n (frame p lo hi rev) = partialIndexCheck pick keep n p lo hi rev := rfl

set_option maxRecDepth 80000 in
private theorem checked_five : sparseCheck true 5 58 = true := by
  have fe : fiveTerminal = frameCheck (sparseChoices true) (fun xs => xs == exception) 2 := by
    funext s
    exact automaticCheck_eq _ _ 2 _ _ _ _
  have ht : fiveStates.all (frameCheck (sparseChoices true) (fun xs => xs == exception) 2) := by
    rw [← fe]
    exact five_terminals
  have hm := frontier_certificate five_guards five_equality ht
  have h := frontier_certificate first_five_guards first_five_equality hm
  have hh := List.all_eq_true.mp h (frame 58 closedLower closedUpper []) (by simp [fiveStart])
  simpa only [sparseCheck,run_frame,Nat.reduceAdd] using hh

/-- Exponent four at 83 is impossible in this slice; its exclusion suffices
to rule out the five remaining prime bases when the least is at least 59. -/
theorem large_prime_interval_five_large_min {xs : List ℕ} (e : ℕ → ℕ) (hsort : xs.Pairwise (· < ·))
    (hall : ∀ p ∈ xs, 29 ≤ p ∧ p.Prime ∧ p%6 = 5 ∧ p ≠ 131 ∧ p ≠ 21491 ∧ 4 ≤ e p ∧
      (e p%6 = 0 ∨ e p%6 = 4) ∧ ¬(p%5 = 1 ∧ 5 ∣ e p + 1))
    (hlo : componentAbundancy 131 10 * componentAbundancy 21491 28 *
      (xs.map (fun p => componentAbundancy p (e p))).prod < (2950753/2815321:ℚ))
    (hhi : (2950753/2815321:ℚ) < primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit 7000000000000 * (xs.map (fun p => componentAbundancy p (e p))).prod)
    (hlen : xs.length = 5) (hm : ∀ p ∈ xs, 59 ≤ p) (h83 : ∀ p ∈ xs, p=83 → e p≠4) : False := by
  have hc : sparseCheck true xs.length 58 = true := by rw [hlen]; exact checked_five
  have hx := sparse_result (start:=58) (b:=true) e hsort hall hlo hhi
    (fun p hp => by have := hm p hp; omega) (fun p hp _ => h83 p hp) hc
  rw [hx] at hlen
  exact (by decide : ([29,251,5231,5792789] : List ℕ).length ≠ 5) hlen

end OddPerfect.FiveThirds
