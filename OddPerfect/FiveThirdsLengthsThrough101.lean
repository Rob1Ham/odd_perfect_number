module

public import OddPerfect.FiveThirdsLength53Count
public import OddPerfect.FiveThirdsLength89Prime
import all OddPerfect.FiveThirdsSixtyOneLengths
import OddPerfect.SizeIndex300.Primes06
import Mathlib.Tactic.NormNum.Prime

/-!
# Exponent lengths at 61 through 101

BRANCH_MAP: A1. Closure: exclude lengths divisible by 19, 83, 89 or 101 in
the two-residue-prime family. This leaves exponents 4 and 52 below 106,
both of which force at least twelve distinct prime factors in the original
odd perfect number. The fixed geometric-sum factors come from the published
Brent–Montgomery–te Riele tables and Brent's September 2011 update.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction

private abbrev length83Prime : ℕ :=
  112558099261012009195559934112878460530409982687138540328308072080847191

/-- The two largest certificates here verify the remaining factor at length
83 and the published p155 at length 89. -/
theorem sixty_one_lengths_nineteen_eighty_three_eighty_nine_one_o_one {v : ℕ}
    (hv : 0 < v) (h : 61 * sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) :
    (¬19 ∣ v.factorization 61+1) ∧ (¬83 ∣ v.factorization 61+1) ∧
    (¬89 ∣ v.factorization 61+1) ∧ (¬101 ∣ v.factorization 61+1) := by
  have hp : Nat.Prime 61 := by decide
  have q83 : Nat.Prime length83Prime :=
    IndexComponent.Size300.bankLeaf420.prime_of_contains IndexComponent.Size300.bankLeaf420_valid
      (by decide +kernel)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply length_excludes_output (q := 229) hv h hs (by decide) (by norm_num)
      (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]
    decide +kernel
  · apply length_excludes_output (q := length83Prime) hv h hs (by decide) q83
      (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]
    decide +kernel
  · apply length_excludes_output (q := largeLength89Factor) hv h hs (by decide)
      length_eighty_nine_output_prime (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]
    decide +kernel
  · apply length_excludes_output (q := 205852747) hv h hs (by decide) (by norm_num)
      (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]
    decide +kernel

/-- Below exponent 106 only the fourth and the 52nd powers of 61 survive. -/
theorem sixty_one_exponent_four_or_fifty_two_or_ge_one_hundred_six {v : ℕ}
    (hv : 0 < v) (h : 61 * sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) :
    v.factorization 61 = 4 ∨ v.factorization 61 = 52 ∨ 106 ≤ v.factorization 61 := by
  rcases sixty_one_exponent_four_or_fifty_two_or_ge_eighty_two hv h hs with four | fiftyTwo | lower
  · exact Or.inl four
  · exact Or.inr (Or.inl fiftyTwo)
  right; right
  by_contra! small
  have residue := sixty_one_exponent_mod_six hv h hs
  obtain ⟨h19,h83,h89,h101⟩ :=
    sixty_one_lengths_nineteen_eighty_three_eighty_nine_one_o_one hv h hs
  have alternatives : v.factorization 61 = 82 ∨ v.factorization 61 = 88 ∨
      v.factorization 61 = 94 ∨ v.factorization 61 = 100 := by omega
  rcases alternatives with eq | eq | eq | eq <;> simp [eq] at *

/-- With at most eleven distinct primes in the original number, the exponent
at 61 is at least 106. The length divisibility exclusions apply at all sizes. -/
theorem five_thirds_sixty_one_ge_one_hundred_six_of_card_le_eleven {d : ℕ}
    (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) : 106 ≤ d.factorization 61 := by
  obtain ⟨v, _, hv, balance, res, same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have prior := five_thirds_sixty_one_ge_eighty_two_of_card_le_eleven hd h hc small
  have cases := sixty_one_exponent_four_or_fifty_two_or_ge_one_hundred_six hv balance res
  omega

end OddPerfect.FiveThirds
