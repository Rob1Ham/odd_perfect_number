module

public import OddPerfect.FiveThirdsTwentyNineNineteen
public import OddPerfect.FiveThirdsTwentyNineExponent
public import OddPerfect.FiveThirdsResidualCard

/-!
# The component at 29 in a twelve-prime candidate

BRANCH_MAP: A1.
Closure: exclude every exact-four candidate with at most twelve distinct
prime divisors when 19 divides the exponent of 29 plus one.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction

theorem five_thirds_fourth_card_ge_thirteen_of_29_length19 {d : ℕ} (hd : 0 < d)
    (h : 3 * sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (he : d.factorization 61=4) (length : 19 ∣ d.factorization 29+1) :
    13 ≤ (5*d).primeFactors.card := by
  obtain ⟨u,hu,sq,bal,support,decomp,card⟩ := five_thirds_fourth_support_card hd h hc he
  have same : d.factorization 29 = u.factorization 29 := by
    rw [decomp,Nat.factorization_mul (by decide) hu.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬29 ∣ 3^2*13^2*61^4),zero_add]
  rw [same] at length
  have pos := Nat.le_of_dvd (Nat.succ_pos _) length
  have mem : 29 ∈ u.primeFactors := Nat.mem_primeFactors.mpr
    ⟨(by decide : Nat.Prime 29),Nat.dvd_of_factorization_pos (by omega : u.factorization 29 ≠ 0),hu.ne'⟩
  have eight := residual_card_ge_eight hu.ne' sq bal support
  by_contra! small
  have size : u.primeFactors.card=8 := by omega
  exact eight_nineteen_not_dvd_twenty_nine_length hu.ne' sq bal support size mem length

/-- Under the twelve-prime cap, even the exceptional length divisor 19 is excluded. -/
theorem five_thirds_fourth_twenty_nine_length_prime_ge_ninety_seven {d p : ℕ}
    (hd : 0<d) (h : 3 * sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun q => q%3=1)).card ≤ 2)
    (he : d.factorization 61=4) (h29 : 29 ∣ d) (small : (5*d).primeFactors.card ≤ 12)
    (hp : p.Prime) (div : p ∣ d.factorization 29+1) : 97 ≤ p := by
  rcases twenty_nine_length_prime_divisor hd h hc h29 hp div with rfl | large
  · have := five_thirds_fourth_card_ge_thirteen_of_29_length19 hd h hc he div
    omega
  · exact large

/-- In the smallest still possible support, the component at 29 is at least 29^96. -/
theorem five_thirds_fourth_twenty_nine_exponent_ge_ninety_six_of_card_le_twelve {d : ℕ}
    (hd : 0<d) (h : 3 * sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (he : d.factorization 61=4) (hp : 29 ∣ d) (small : (5*d).primeFactors.card ≤ 12) :
    96 ≤ d.factorization 29 := by
  rcases five_thirds_twenty_nine_exponent_gap hd h hc hp with old | large
  · have length : 19 ∣ d.factorization 29+1 := by rw [old]
    have := five_thirds_fourth_card_ge_thirteen_of_29_length19 hd h hc he length
    omega
  · exact large

end OddPerfect.FiveThirds
