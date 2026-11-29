module

public import OddPerfect.FiveThirdsForcedLengths
import OddPerfect.Reciprocity
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# Returning the forced prime 21491 in the fourth-power cofactor

BRANCH_MAP: A1.
Closure: exclude every collection of residual sources outside 131 and 21491
with total 21491-adic contribution at most 28, regardless of support size.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem returnPrime : Nat.Prime 21491 := by norm_num

private theorem lengthTwentyNinePrime : Nat.Prime 4353510938419 := by
  apply lucas_primality 4353510938419 (2 : ZMod 4353510938419)
  · decide +kernel
  · intro q hq hd
    rw [show 4353510938419 - 1 = 2*3*3*29*60161*138629 by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 29),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 60161),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 138629)] at hd
    rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel

/-- A length divisible by 29 would force the prime 4353510938419, one modulo three. -/
theorem residual_return_length_not_dvd_twenty_nine {u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q % 3 = 2) : ¬29 ∣ u.factorization 21491 + 1 := by
  have hr := Nat.mem_primeFactors.mpr ⟨returnPrime,(FiveThirdsCofactor.residual_forced_primes h).2,hu⟩
  exact residual_forbids_order (q := 4353510938419) hu h hs hr lengthTwentyNinePrime
    (by decide) (by decide) (by decide) (by decide)

/-- The forced 21491-component has exponent at least thirty. -/
theorem residual_return_exponent_ge_thirty {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q % 3 = 2) :
    30 ≤ u.factorization 21491 := by
  have hlow := (residual_forced_exponent_bounds hu hsq h hs).2
  have h29 := residual_return_length_not_dvd_twenty_nine hu h hs
  have heven := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq _ returnPrime)
  omega

/-- A supplier at an even exponent must be a nonzero square modulo 21491. -/
theorem return_supplier_half_power {p e : ℕ} (hp : p.Prime) (he : Even e)
    (hd : 21491 ∣ sigma 1 (p^e)) : (p : ZMod 21491)^10745 = 1 := by
  let : Fact (Nat.Prime 21491) := ⟨returnPrime⟩
  have h0 : (p : ZMod 21491) ≠ 0 := by
    intro hzero
    have hpne : (p : ZMod 21491) ≠ 1 := by rw [hzero]; decide
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp returnPrime, ite_eq_right hpne,
      hzero, orderOf_zero, zero_dvd_iff] at hd
    omega
  exact (ZMod.euler_criterion 21491 h0).mp (isSquare_of_dvd_sigma_even hp returnPrime he hd)

/-- The four possible least bases in the eight-prime calculation, 131 and
21491 itself cannot supply 21491 at any even exponent. -/
theorem return_nonsuppliers {p e : ℕ} (hp : p.Prime) (he : Even e)
    (hc : p ∈ ({29,41,47,53,131,21491} : Finset ℕ)) : ¬21491 ∣ sigma 1 (p^e) := by
  intro hd
  have hw := return_supplier_half_power hp he hd
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (by decide : ¬ _) hw

/-- The other components return exactly one less 21491 than its exponent in the cofactor. -/
theorem residual_return_budget {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h : ResidualBalance u) :
    (∑ p ∈ (u.primeFactors.erase 131).erase 21491,
      (sigma 1 (p ^ u.factorization p)).factorization 21491) + 1 = u.factorization 21491 := by
  have hv := congrArg (fun n : ℕ => n.factorization 21491) h
  change (131 * 21491 * sigma 1 u).factorization 21491 = (13 * 61^3 * u).factorization 21491 at hv
  rw [Nat.factorization_mul (by decide) (sigma_pos 1 _ hu).ne', Finsupp.add_apply,
      Nat.factorization_mul (by decide : (131:ℕ) ≠ 0) returnPrime.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬21491 ∣ 131), returnPrime.factorization_self,
      Nat.factorization_mul (by decide) hu, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬21491 ∣ 13 * 61^3)] at hv
  rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu] at hv
  let w (p : ℕ) := (sigma 1 (p ^ u.factorization p)).factorization 21491
  have htot : (∑ p ∈ u.primeFactors, w p) + 1 = u.factorization 21491 := by
    change 0+1+(∏ p ∈ u.primeFactors, sigma 1 (p^u.factorization p)).factorization 21491 =
      0+u.factorization 21491 at hv
    rw [Nat.factorization_prod_apply (fun p hp => (sigma_pos 1 _
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne')] at hv
    simpa only [w, zero_add, Nat.add_comm 1] using hv
  have hz {p : ℕ} (hp : p.Prime) (hc : p ∈ ({29,41,47,53,131,21491} : Finset ℕ)) :
      w p = 0 := Nat.factorization_eq_zero_of_not_dvd
    (return_nonsuppliers hp (Nat.isSquare_iff_even_factorization.mp hsq _ hp) hc)
  obtain ⟨hf,hr⟩ := FiveThirdsCofactor.residual_forced_primes h
  have hm := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 131),hf,hu⟩
  have hrm : 21491 ∈ u.primeFactors.erase 131 := mem_erase.mpr
    ⟨by decide, Nat.mem_primeFactors.mpr ⟨returnPrime,hr,hu⟩⟩
  have h1 := sum_erase_add _ w hm
  have h2 := sum_erase_add _ w hrm
  rw [hz (by norm_num : Nat.Prime 131) (by decide), add_zero] at h1
  rw [hz returnPrime (by decide), add_zero] at h2
  change (∑ p ∈ (u.primeFactors.erase 131).erase 21491, w p) + 1 = _
  rwa [h2,h1]

/-- Outside 131 and 21491 at least 29 copies of 21491 must be supplied. -/
theorem residual_return_demand {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q % 3 = 2) :
    29 ≤ ∑ p ∈ (u.primeFactors.erase 131).erase 21491,
      (sigma 1 (p ^ u.factorization p)).factorization 21491 := by
  have := residual_return_exponent_ge_thirty hu hsq h hs
  have := residual_return_budget hu hsq h
  omega

end OddPerfect.FiveThirds
