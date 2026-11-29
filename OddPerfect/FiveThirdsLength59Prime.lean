module

public import OddPerfect.FiveThirdsSixtyOneLengths
import all OddPerfect.FiveThirdsSixtyOneLengths
import OddPerfect.SizeIndex300.Primes11
import Mathlib.Tactic.NormNum.Prime

/-!
# Three forbidden divisors of the exponent length at 61

BRANCH_MAP: A1.
Closure: Exclude every two-residue-prime witness whose exponent length at 61
is divisible by 13, 59 or 71. Below exponent 82 only 4 and 52 survive.

The minus rows at base 61 in the Brent–Montgomery–te Riele Millennium tables
give these factors. The length-59 row labels its largest factor p86. Its
numerical value and Lucas certificate are already in the project's size-300
prime bank. Only its primality is used here. Cohen and Williams also used the
length-13 factor 187123 in the proof of Theorem 2 of “Extensions of some
results concerning odd perfect numbers”, Fibonacci Quarterly 23 (1985), p. 74.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction

/-- The 86-digit prime denoted by p86 in row 61, 59 minus. -/
abbrev largeLength59Factor : ℕ :=
  45765542239805727756249259984195022727099019288437016468311336590418178576565571345601

/-- This Lucas certificate is shared with the factor-chain proof at size 10^300. -/
theorem length_fifty_nine_output_prime : Nat.Prime largeLength59Factor :=
  IndexComponent.Size300.bankLeaf430.prime_of_contains IndexComponent.Size300.bankLeaf430_valid
    (by decide +kernel)

/-- Each length multiple would force a prime exceeding 61 and one modulo three. -/
theorem sixty_one_lengths_thirteen_fifty_nine_seventy_one {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61) :
    (¬13 ∣ v.factorization 61+1) ∧ (¬59 ∣ v.factorization 61+1) ∧
    (¬71 ∣ v.factorization 61+1) := by
  have hp : Nat.Prime 61 := by decide
  refine ⟨?_, ?_, ?_⟩
  · apply length_excludes_output (q := 187123) hv h hs (by decide) (by norm_num)
      (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]
    decide +kernel
  · apply length_excludes_output (q := largeLength59Factor) hv h hs (by decide)
      length_fifty_nine_output_prime (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]
    decide +kernel
  · apply length_excludes_output (q := 2557) hv h hs (by decide) (by norm_num)
      (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]
    decide +kernel

/-- In the two-residue-prime family the exponents at 61 below 82 are 4 and 52. -/
theorem sixty_one_exponent_four_or_fifty_two_or_ge_eighty_two {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61) :
    v.factorization 61 = 4 ∨ v.factorization 61 = 52 ∨ 82 ≤ v.factorization 61 := by
  rcases sixty_one_exponent_four_or_ge_fifty_two hv h hs with four | lower
  · exact Or.inl four
  have hm := sixty_one_exponent_mod_six hv h hs
  have eleven := (sixty_one_length_exclusions hv h hs).1
  obtain ⟨thirteen, fiftyNine, seventyOne⟩ := sixty_one_lengths_thirteen_fifty_nine_seventy_one hv h hs
  by_cases high : 82 ≤ v.factorization 61
  · exact Or.inr (Or.inr high)
  have cases : v.factorization 61 = 52 ∨ v.factorization 61 = 58 ∨
      v.factorization 61 = 64 ∨ v.factorization 61 = 70 ∨ v.factorization 61 = 76 := by omega
  rcases cases with H | H | H | H | H
  · exact Or.inr (Or.inl H)
  all_goals simp [H] at *

end OddPerfect.FiveThirds
