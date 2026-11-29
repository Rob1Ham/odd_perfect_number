module

public import OddPerfect.FiveThirdsElevenPrefix
import Mathlib.Data.ZMod.Basic

/-!
# A second prime with exponent at least four in the 3⁴·11⁴ branch

BRANCH_MAP: ROOT (five-thirds).
Closure: This excludes the whole family with every residual exponent away from
3221 equal to two, for arbitrary support and arbitrary exponent at 3221.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- The quadratic divisor sum of a prime square never supplies 11. -/
theorem eleven_not_dvd_prime_square_sigma {p : ℕ} (hp : p.Prime) :
    ¬11 ∣ sigma 1 (p^2) := by
  have noRoot : ∀ x : ZMod 11, 1+x+x^2 ≠ 0 := by decide +kernel
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (sigma 1 (p^2)) 11).mpr hd
  rw [sigma_one_apply_prime_pow hp] at hz
  simp only [sum_range_succ, sum_range_zero, pow_zero, zero_add, pow_one,
    Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hz
  exact noRoot p hz

/-- In a genuine residual witness, a full component away from 3221 supplies 11
and its even exponent is at least four. -/
theorem eleven_large_exponent_supplier {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t) :
    ∃ p ∈ t.primeFactors, p≠3221 ∧ 11 ∣ sigma 1 (p^t.factorization p) ∧
      Even (t.factorization p) ∧ 4≤t.factorization p := by
  have prime11 : Nat.Prime 11 := by decide
  have hd : 11 ∣ 3221*sigma 1 t := by
    rw [h]
    exact dvd_mul_of_dvd_left (by decide : 11 ∣ 3267) t
  have hdσ := (prime11.dvd_mul.mp hd).resolve_left (by decide : ¬11 ∣ 3221)
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht.ne'] at hdσ
  obtain ⟨p, hpm, hsup⟩ := (prime11.prime.dvd_finsetProd_iff _).mp hdσ
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hne : p≠3221 := by
    rintro rfl
    exact (eleven_3221_external_supply ht h).2.1 hsup
  have hev := Nat.isSquare_iff_even_factorization.mp (eleven_cofactor_shape ht h).2.1 p hp
  have hpos := hp.factorization_pos_of_dvd ht.ne' (Nat.dvd_of_mem_primeFactors hpm)
  have hnot : t.factorization p ≠ 2 := by
    intro heq
    exact eleven_not_dvd_prime_square_sigma hp (heq ▸ hsup)
  exact ⟨p,hpm,hne,hsup,hev,by have := Nat.even_iff.mp hev; omega⟩

/-- All residual exponents outside 3221 being two excludes the residual ratio. -/
theorem eleven_all_other_exponents_two_excluded {t : ℕ} (ht : 0<t)
    (htwo : ∀ p ∈ t.primeFactors, p≠3221 → t.factorization p=2) :
    3221*sigma 1 t ≠ 3267*t := by
  intro h
  obtain ⟨p,hpm,hne,_,_,hfour⟩ := eleven_large_exponent_supplier ht h
  have := htwo p hpm hne
  omega

/-- With the fixed prime powers coprime to the residual cofactor, the excluded
exponent pattern prevents the original integer from being perfect. -/
theorem eleven_not_perfect_of_all_other_exponents_two {t : ℕ} (ht : 0<t)
    (hc : Nat.Coprime (5*(3^4*11^4)) t)
    (htwo : ∀ p ∈ t.primeFactors, p≠3221 → t.factorization p=2) :
    ¬(5*(3^4*11^4*t)).Perfect := by
  intro hp
  rw [←Nat.mul_assoc] at hp
  have hsum := (Nat.perfect_iff_sum_divisors_eq_two_mul
    (Nat.mul_pos (by decide : 0<5*(3^4*11^4)) ht)).mp hp
  have hfixed : sigma 1 (5*(3^4*11^4)) = 6*121*(5*3221) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 (3^4*11^4)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (11^4)),
      sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
      sigma_one_apply]
    decide +kernel
  rw [←sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc, hfixed] at hsum
  exact eleven_all_other_exponents_two_excluded ht htwo (by omega)

end OddPerfect.FiveThirds
