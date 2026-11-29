module

public import OddPerfect.FiveThirdsIntervalCover
import Mathlib.Tactic.IntervalCases

/-!
# At most three free residual primes

BRANCH_MAP: A1.
Closure: Exclude at most three free primes at the large-prime cutoff.
-/

public section
namespace OddPerfect.FiveThirds

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 80000 in
private theorem checked_three (n : Fin 4) :
    smallSupportCheck false n 28 = true := by
  obtain ⟨n, hn⟩ := n
  change smallSupportCheck false n 28 = true
  interval_cases n <;> decide +kernel

/-- Once the largest prime exceeds seven trillion, the two fixed primes and
three or fewer other free bases cannot attain the residual index. -/
theorem large_prime_interval_three {xs : List ℕ} (e : ℕ → ℕ) (hsort : xs.Pairwise (· < ·))
    (hall : ∀ p ∈ xs, 29 ≤ p ∧ p.Prime ∧ p%6 = 5 ∧ p ≠ 131 ∧ p ≠ 21491 ∧ 4 ≤ e p ∧
      (e p%6 = 0 ∨ e p%6 = 4) ∧ ¬(p%5 = 1 ∧ 5 ∣ e p + 1))
    (hlo : componentAbundancy 131 10 * componentAbundancy 21491 28 *
      (xs.map (fun p => componentAbundancy p (e p))).prod < (2950753/2815321:ℚ))
    (hhi : (2950753/2815321:ℚ) < primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit 7000000000000 * (xs.map (fun p => componentAbundancy p (e p))).prod)
    (hlen : xs.length ≤ 3) : False := by
  have hc := checked_three ⟨xs.length, by omega⟩
  have he := large_prime_interval_of_check e hsort hall hlo hhi
    (fun p hp => by have := (hall p hp).1; omega) (by simp) hc
  rw [he] at hlen
  exact (by decide : ¬([29,251,5231,5792789] : List ℕ).length ≤ 3) hlen

end OddPerfect.FiveThirds
