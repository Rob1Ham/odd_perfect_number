module

public import OddPerfect.FiveThirdsLength59Prime
public import OddPerfect.FiveThirdsResidualCard
public import OddPerfect.FiveThirdsHighRootSize
public import OddPerfect.FiveThirdsLength53Support
public import OddPerfect.FiveThirdsLength53Product
public import OddPerfect.FiveThirdsLength53Intervals

/-!
# Twelve distinct primes when the exponent length at 61 is divisible by 53

BRANCH_MAP: A1. Closure: exclude every five-thirds witness in the two-residue-
prime family with that length divisor and at most eleven prime divisors of 5d.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction

/-- The twelve-prime lower bound holds for every multiple of 53 as the length
at 61, with no upper bound on the size of the remaining prime factors. -/
theorem five_thirds_card_ge_twelve_of_length_fifty_three {d : ℕ} (hd : 0 < d)
    (h : 3 * sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (len : 53 ∣ d.factorization 61+1) : 12 ≤ (5*d).primeFactors.card := by
  by_contra! small
  obtain ⟨v, _, hv, balance, residues, lengthV, forced, slots, h29⟩ :=
    length_fifty_three_small_witness hd h hc len (by omega)
  have high := Nat.le_of_dvd (Nat.succ_pos _) lengthV
  obtain ⟨Q, hQ, large, _⟩ :=
    large_outside_supplier_of_fifty_two_le hv balance residues (by omega) (by omega)
  obtain ⟨xs, sorted, size, good, lower, upper⟩ :=
    length_fifty_three_product_input hv balance residues forced slots hQ large h29
  exact length_fifty_three_intervals (fun p => v.factorization p) sorted good size lower upper

/-- Fewer than twelve distinct primes force the 61-exponent to at least 82. -/
theorem five_thirds_sixty_one_ge_eighty_two_of_card_le_eleven {d : ℕ} (hd : 0 < d)
    (h : 3 * sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) : 82 ≤ d.factorization 61 := by
  obtain ⟨v, _, hv, balance, residues, same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have cases := sixty_one_exponent_four_or_fifty_two_or_ge_eighty_two hv balance residues
  rw [← same] at cases
  rcases cases with four | fiftyTwo | large
  · have := five_thirds_fourth_card_ge_twelve hd h hc four
    omega
  · have len : 53 ∣ d.factorization 61+1 := by rw [fiftyTwo]
    have := five_thirds_card_ge_twelve_of_length_fifty_three hd h hc len
    omega
  · exact large

end OddPerfect.FiveThirds
