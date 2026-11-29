module

public import OddPerfect.FiveThirdsTwentyNineCard
import OddPerfect.FiveThirdsLengthThirtyOne
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

/-!
# Total multiplicity in a twelve-prime candidate containing 29

BRANCH_MAP: A1.
Closure: Exclude every exact-four candidate with 29, at most twelve distinct
prime divisors and fewer than 207 prime divisors counted with multiplicity.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem residual_multiplicity {u : ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ p ∈ u.primeFactors, p%3=2)
    (hk : u.primeFactors.card=8) (h29 : 96≤u.factorization 29) : 198≤cardFactors u := by
  have h131 := (residual_forced_exponent_bounds hu hsq h hs).1
  have hr := (residual_return_exponent_gap hu hsq h hs).resolve_left (fun eq =>
    residual_not_length_thirty_one_of_card_le_nine hu hsq h hs (by omega) (by simp [eq]))
  have m29 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 29),
    Nat.dvd_of_factorization_pos (by omega : u.factorization 29≠0),hu⟩
  have d131 := (FiveThirdsCofactor.residual_forced_primes h).1
  have dr := (FiveThirdsCofactor.residual_forced_primes h).2
  have m131 : 131 ∈ u.primeFactors.erase 29 := mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide,d131,hu⟩⟩
  have mr : 21491 ∈ (u.primeFactors.erase 29).erase 131 := mem_erase.mpr ⟨by decide,
    mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,dr,hu⟩⟩⟩
  let other := ((u.primeFactors.erase 29).erase 131).erase 21491
  have size : other.card=5 := by
    dsimp [other]
    have := card_erase_add_one m29
    have := card_erase_add_one m131
    have := card_erase_add_one mr
    omega
  have minPow : ∀ p∈other, 4≤u.factorization p := by
    intro p hp
    have mem := (mem_erase.mp (mem_erase.mp (mem_erase.mp hp).2).2).2
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.factorization_pos_of_dvd hu (Nat.dvd_of_mem_primeFactors mem)
    have even := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq p prime)
    have length := three_not_dvd_residual_length hu h hs mem
    omega
  have total := Finset.sum_le_sum minPow
  change (∑ _p ∈ other, (4:ℕ)) ≤ ∑ p ∈ other, u.factorization p at total
  simp only [sum_const,size,nsmul_eq_mul] at total
  rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    ← add_sum_erase _ _ m29, ← add_sum_erase _ _ m131, ← add_sum_erase _ _ mr]
  change 198 ≤ u.factorization 29 + (u.factorization 131 +
    (u.factorization 21491 + ∑ p ∈ other, u.factorization p))
  omega

/-- Counted with multiplicity, every such odd perfect number has at least
207 prime factors. The bound is conditional on the stated distinct-prime cap. -/
theorem five_thirds_fourth_card_factors_ge_207_of_29_of_card_le_twelve {d : ℕ}
    (hd : 0<d) (h : 3 * sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (he : d.factorization 61=4) (p29 : 29 ∣ d) (small : (5*d).primeFactors.card ≤ 12) :
    207 ≤ cardFactors (5*d) := by
  have large := five_thirds_fourth_twenty_nine_exponent_ge_ninety_six_of_card_le_twelve hd h hc he p29 small
  obtain ⟨u,hu,sq,bal,support,decomp,card⟩ := five_thirds_fourth_support_card hd h hc he
  have eight := residual_card_ge_eight hu.ne' sq bal support
  rw [card] at small
  have exactEight : u.primeFactors.card = 8 :=
    le_antisymm (Nat.le_of_add_le_add_right (show u.primeFactors.card+4 ≤ 8+4 from small)) eight
  rw [decomp,Nat.factorization_mul (by decide) hu.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬29 ∣ 3^2*13^2*61^4),zero_add] at large
  have rest := residual_multiplicity hu.ne' sq bal support exactEight large
  rw [decomp,← Nat.mul_assoc 5,cardFactors_mul (by decide) hu.ne']
  have base : cardFactors (5*(3^2*13^2*61^4))=9 := by
    rw [cardFactors_mul (by decide) (by decide),cardFactors_mul (by decide) (by decide),
      cardFactors_mul (by decide) (by decide),cardFactors_apply_prime (by decide : Nat.Prime 5),
      cardFactors_apply_prime_pow (by decide : Nat.Prime 3),
      cardFactors_apply_prime_pow (by decide : Nat.Prime 13),
      cardFactors_apply_prime_pow (by decide : Nat.Prime 61)]
  rw [base]
  exact Nat.add_le_add_left rest 9

end OddPerfect.FiveThirds
