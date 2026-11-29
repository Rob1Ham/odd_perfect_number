module

public import OddPerfect.FiveThirdsThreeHighSmall

/-!
# Finite abundancy comparisons when the exponent at 61 can vary

BRANCH_MAP: ROOT. Rule out at most three additional high exponents when 131 and
21491 are present with exact components 5, 3² and 13², for every exponent at 61.
These comparisons use the least and greatest possible residual index.
-/

public section

namespace OddPerfect.FiveThirds.FiniteThreeHigh

/-- A small square cannot send all its factors to the five named primes. -/
theorem small_requires_external {x : ℕ} (hp : x.Prime) (lo : 29≤x) (hi : x≤10000)
    (hm : x%3=2) (hn : x≠131) :
    ∃ p : ℕ, p.Prime ∧ p∣x^2+x+1 ∧ p∉([13,61,17293,421,1097113] : List ℕ) := by
  by_contra! bad
  have H := small_mem_of_support (h:=2) Nat.prime_two hp lo hi hm hn (by
    intro p pp hd
    have hs : p=13 ∨ p=61 ∨ p=17293 ∨ p=421 ∨ p=1097113 := by simpa using bad p pp hd
    tauto)
  have absent : ∀ z∈rows, z.1≠2 := by decide +kernel
  exact (absent _ H) rfl

/-- The finite table misses every residual target in the variable-exponent range. -/
theorem variable_row_gap {h x : ℕ} (hx : (h,x)∈rows) :
    (2950753/2815321:ℚ)<lower h x ∨
      primeAbundancyLimit 131 * primeAbundancyLimit 21491 * primeAbundancyLimit 17293 *
        primeAbundancyLimit h * componentAbundancy x 2 * (100000/99617)<(3900/3721:ℚ) := by
  have all : ∀ z∈rows, (2950753/2815321:ℚ)<lower z.1 z.2 ∨
      primeAbundancyLimit 131 * primeAbundancyLimit 21491 * primeAbundancyLimit 17293 *
        primeAbundancyLimit z.1 * componentAbundancy z.2 2 * (100000/99617)<(3900/3721:ℚ) := by
    decide +kernel
  exact all (h,x) hx

theorem variable_no_small {h : ℕ} (hh : 29≤h) :
    primeAbundancyLimit 131 * primeAbundancyLimit 21491 * primeAbundancyLimit 17293 *
      primeAbundancyLimit h * (100000/99617)<(3900/3721:ℚ) := by
  have lim := primeAbundancyLimit_antitone (by decide : 1<29) hh
  have pol : 0≤primeAbundancyLimit 131 * primeAbundancyLimit 21491 * primeAbundancyLimit 17293 := by decide +kernel
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lim pol) (by norm_num))
    (by decide +kernel)

theorem named_only_no_small :
    primeAbundancyLimit 131 * primeAbundancyLimit 21491 * primeAbundancyLimit 17293 *
      primeAbundancyLimit 421 * primeAbundancyLimit 1097113 * (100/99)<(3900/3721:ℚ) := by
  decide +kernel

end OddPerfect.FiveThirds.FiniteThreeHigh
