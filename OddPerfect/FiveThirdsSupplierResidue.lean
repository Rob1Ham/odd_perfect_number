module

public import OddPerfect.FiveThirdsSuppliers
import Mathlib.Tactic.NormNum.Prime

/-!
# An obstruction to joint supply at 13 and 61

BRANCH_MAP: A1

Closure: Every such supplier is impossible because 6397 divides its true divisor sum and cannot divide the residual cofactor.

The numerical example and its prior-art context are recorded in
`research/FIVE_THIRDS_PRIOR_ART.md`. The congruence proof applies to the
entire residue class and to unbounded exponents.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction

/-- An order dividing the component length forces an output at every prime
where the base differs from one. The residual support therefore forbids
each such output at a prime one modulo three outside the numerator. -/
theorem residual_forbids_order {q p u d : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hres : ∀ r ∈ u.primeFactors, r % 3 = 2) (hp : p ∈ u.primeFactors)
    (hq : q.Prime) (hq3 : q % 3 = 1) (hqB : ¬q ∣ 13 * 61^3)
    (hne : (p : ZMod q) ≠ 1) (hpow : (p : ZMod q)^d = 1) :
    ¬d ∣ u.factorization p + 1 := by
  intro hlen
  apply residual_forbids_component_divisor hu h hres hp hq hq3 hqB
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff (Nat.prime_of_mem_primeFactors hp) hq,
    ite_eq_right hne]
  exact (orderOf_dvd_of_pow_eq_one hpow).trans hlen

/-- No prime with the same residue as 12689 modulo 6397 can have a residual
component length divisible by thirteen. -/
theorem residual_forbids_12689_class {p u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hres : ∀ r ∈ u.primeFactors, r % 3 = 2) (hp : p ∈ u.primeFactors)
    (hclass : p ≡ 12689 [MOD 6397]) : ¬13 ∣ u.factorization p + 1 := by
  have hz := (ZMod.natCast_eq_natCast_iff p 12689 6397).mpr hclass
  apply residual_forbids_order (q := 6397) hu h hres hp (by norm_num) (by decide) (by decide)
  · rw [hz]; decide
  · rw [hz]; decide

/-- At length 13·61³ the prime 12689 supplies exactly one copy of 13 and three
of 61. Its divisor sum also contains 6397. The exponent is zero modulo six. -/
theorem sample_joint_supply :
    let e : ℕ := 13 * 61^3 - 1
    Nat.Prime 12689 ∧ 12689 % 3 = 2 ∧ e % 6 = 0 ∧
      (sigma 1 (12689^e)).factorization 13 = 1 ∧
      (sigma 1 (12689^e)).factorization 61 = 3 ∧ 6397 ∣ sigma 1 (12689^e) := by
  let e : ℕ := 13 * 61^3 - 1
  have he : e + 1 = 13 * 61^3 := by decide
  have hp : Nat.Prime 12689 := by norm_num
  have h13 : Nat.Prime 13 := by decide
  have h61 : Nat.Prime 61 := by decide
  refine ⟨hp, by decide, by decide, ?_, ?_, ?_⟩
  · rw [sigma_factorization_of_dvd_pred h13 (by decide) hp (by decide), he,
      Nat.factorization_mul h13.ne_zero (by decide), Finsupp.add_apply, h13.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬13 ∣ 61^3), add_zero]
  · rw [sigma_factorization_of_dvd_pred h61 (by decide) hp (by decide), he,
      Nat.factorization_mul h13.ne_zero (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬61 ∣ 13), zero_add,
      h61.factorization_pow, Finsupp.single_eq_same]
  · rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp (by norm_num : Nat.Prime 6397),
      ite_eq_right (by decide : ((12689:ℕ) : ZMod 6397) ≠ 1), he]
    exact (orderOf_dvd_of_pow_eq_one (by decide : ((12689:ℕ) : ZMod 6397)^13 = 1)).trans
      (dvd_mul_right ..)

end OddPerfect.FiveThirds
