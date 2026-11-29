module

public import OddPerfect.FiveThirds257Abundancy
public import OddPerfect.FiveThirds257Count
public import OddPerfect.FiveThirds257Exponent
public import OddPerfect.FiveThirdsSupportCount
import Mathlib.Tactic.NormNum.Prime

/-!
# Fifteen prime factors if 257 occurs in the exact fourth-power branch

BRANCH_MAP: A1.
Closure: rule out every exact-four candidate containing 257 and at most fourteen
distinct prime divisors.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- At exact exponent four of 61, the presence of 257 excludes all candidates
with at most fourteen distinct prime factors in the associated perfect number. -/
theorem five_thirds_fourth_card_ge_fifteen_of_257 {d : ℕ} (hd : 0 < d)
    (h : 3 * sigma 1 d = 5 * d) (hc : (d.primeFactors.filter (fun p => p % 3 = 1)).card ≤ 2)
    (he : d.factorization 61 = 4) (hd257 : 257 ∣ d) : 15 ≤ (5*d).primeFactors.card := by
  obtain ⟨u, hu, hsq, bal, support, eqn, card⟩ := five_thirds_fourth_support_card hd h hc he
  have prime : Nat.Prime 257 := by norm_num
  rw [eqn] at hd257
  have hfixed : ¬257 ∣ 3^2*13^2*61^4 := by decide
  have h257 : 257 ∣ u := (prime.dvd_mul.mp hd257).resolve_left hfixed
  have exponent := residual_257_exponent_ge_twenty_two hu.ne' hsq bal support h257
  have six := residual_257_six hu.ne' hsq bal support exponent
  have eleven := residual_card_ge_eleven_of_257_class hu.ne' bal support h257 six
  rw [card]
  exact Nat.add_le_add_right eleven 4

end OddPerfect.FiveThirds
