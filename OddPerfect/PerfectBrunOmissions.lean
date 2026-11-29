module

public import OddPerfect.FiveThirdsBrunFiniteBound
public import OddPerfect.TothAbundancy
import all OddPerfect.FiveThirdsBrunFiniteBound
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Uniform cost of omitting the prime factors of a perfect number

BRANCH_MAP: ROOT. Bound the total reciprocal contribution from large prime
components whose exponent length is divisible by three, uniformly over every
odd perfect number and every Euler component.

This comparison of the two finite sieve products uses only perfectness.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- The product of the first two reciprocal terms at each prime factor is
at most the exact abundancy index of a perfect number. -/
theorem perfect_prime_factor_product_le_two {N : ℕ} (hN : N.Perfect) :
    (∏ r ∈ N.primeFactors, (1+(r:ℝ)⁻¹)) ≤ 2 := by
  have hsig : sigma 1 N = 2*N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN
  have hrat : (∏ r ∈ N.primeFactors, (1+(r:ℚ)⁻¹)) ≤ 2 := by
    calc _ ≤ ∏ r ∈ N.primeFactors, componentAbundancy r (N.factorization r) := by
           apply prod_le_prod₀ (fun _ _ => by positivity)
           intro r hr
           have prime := Nat.prime_of_mem_primeFactors hr
           have pos := prime.factorization_pos_of_dvd hN.2.ne' (Nat.dvd_of_mem_primeFactors hr)
           simpa [componentAbundancy, sum_range_succ] using
             (componentAbundancy_strictMono prime.pos).monotone (show 1≤N.factorization r from pos)
         _ = (sigma 1 N:ℚ)/N := (OddPerfect.Toth.sigma_ratio_product hN.2).symm
         _ = 2 := by
           rw [hsig, Nat.cast_mul]
           field_simp [show (N:ℚ)≠0 by exact_mod_cast hN.2.ne']
           norm_num
  have lift : ((∏ r ∈ N.primeFactors, (1+(r:ℚ)⁻¹) : ℚ) : ℝ) ≤ 2 := by exact_mod_cast hrat
  simpa [Rat.cast_prod] using lift

/-- Six copies of a prime’s first two abundancy terms compensate for
removing its factor from the main sieve product. -/
theorem brun_omitted_factor_cost {r : ℕ} (hr : r.Prime) :
    0 ≤ 1-brunLocalDensity brunBadResidues r ∧
    1 ≤ (1+(r:ℝ)⁻¹)^6*(1-brunLocalDensity brunBadResidues r) := by
  let u := (r:ℝ)⁻¹
  have hu : 0 ≤ u := inv_nonneg.mpr (Nat.cast_nonneg r)
  have rp : (0:ℝ)<r := by exact_mod_cast hr.pos
  have bound : 1+6*u ≤ (1+u)^6 := by
    simpa using one_add_mul_le_pow (a:=u) (by linarith : -2≤u) 6
  by_cases special : r%105∈squareSieveResidues105
  · have hmod := ((squareSieveResidues105_iff r).mp special).1
    have seven : 7 ≤ r := by
      by_contra! h
      have low := hr.two_le
      have eq : r=4 := by omega
      exact (by decide : ¬ Nat.Prime 4) (eq ▸ hr)
    have usmall : u≤1/7 := by
      rw [show u=(1:ℝ)/r by simp [u], div_le_iff₀ rp]
      have hseven : (7:ℝ)≤r := by exact_mod_cast seven
      linarith
    have den : brunLocalDensity brunBadResidues r=3*u := by
      simp [brunLocalDensity, brun_bad_residues_card hr, special, u, div_eq_mul_inv]
    rw [den]
    have nn : 0≤1-3*u := by linarith
    refine ⟨nn,le_trans ?_ (mul_le_mul_of_nonneg_right bound nn)⟩
    nlinarith only [mul_nonneg hu (show 0≤1-6*u by linarith)]
  · have usmall : u≤1/2 := by
      rw [show u=(1:ℝ)/r by simp [u], div_le_iff₀ rp]
      have hr2 : (2:ℝ)≤r := by exact_mod_cast hr.two_le
      linarith
    have den : brunLocalDensity brunBadResidues r=u := by
      simp [brunLocalDensity, brun_bad_residues_card hr, special, u]
    rw [den]
    have nn : 0≤1-u := by linarith
    refine ⟨nn,le_trans ?_ (mul_le_mul_of_nonneg_right bound nn)⟩
    nlinarith only [mul_nonneg hu (show 0≤5-6*u by linarith)]

/-- Omitting all primes dividing a perfect number costs a factor of at most
64 in the main sieve product; the positive truncation product only decreases. -/
theorem perfect_brun_omission_products {N : ℕ} (hN : N.Perfect) (z : ℕ) :
    let I := Nat.primesLE z
    let J := I \ N.primeFactors
    let g := brunLocalDensity brunBadResidues
    (∏ r ∈ J, (1-g r)) ≤ 64*(∏ r ∈ I, (1-g r)) ∧
      (∏ r ∈ J, (1+2*g r)) ≤ ∏ r ∈ I, (1+2*g r) := by
  classical
  let I := Nat.primesLE z
  let J := I \ N.primeFactors
  let O := I ∩ N.primeFactors
  let g := brunLocalDensity brunBadResidues
  let f := fun r => 1-g r
  let b := fun r : ℕ => 1+(r:ℝ)⁻¹
  have union : I \ O = J := by ext r; simp [J,O]
  have split : J.prod f * O.prod f = I.prod f := by
    rw [← union]
    exact prod_sdiff (show O ⊆ I from inter_subset_left)
  have gain (r : ℕ) : 1≤b r := by exact le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg _))
  have costs : 1 ≤ (O.prod b)^6 * O.prod f := by
    have h := one_le_prod₀ (s:=O) (f:=fun r => (b r)^6*f r) (fun r hr =>
      (brun_omitted_factor_cost (Nat.prime_of_mem_primesLE (mem_inter.mp hr).1)).2)
    simpa only [prod_mul_distrib, prod_pow] using h
  have budget : O.prod b ≤ 2 := (prod_le_prod_of_subset_of_one_le₀
    (show O ⊆ N.primeFactors from inter_subset_right) (fun r _ => zero_le_one.trans (gain r))
    (fun r _ _ => gain r)).trans (perfect_prime_factor_product_le_two hN)
  have positive (D : Finset ℕ) (sub : D ⊆ I) :
      0 ≤ D.prod f := prod_nonneg fun r hr => (brun_omitted_factor_cost
        (Nat.prime_of_mem_primesLE (sub hr))).1
  have oj : 1 ≤ 64*O.prod f := by
    have six : (O.prod b)^6 ≤ (2:ℝ)^6 := pow_le_pow_left₀
      (prod_nonneg (fun r _ => zero_le_one.trans (gain r))) budget 6
    exact costs.trans (by simpa only [show (2:ℝ)^6=64 by norm_num] using
      mul_le_mul_of_nonneg_right six (positive O inter_subset_left))
  constructor
  · calc J.prod f = J.prod f*1 := (mul_one _).symm
         _ ≤ J.prod f*(64*O.prod f) := mul_le_mul_of_nonneg_left oj (positive J sdiff_subset)
         _ = 64*(I.prod f) := by rw [← split]; ring
  · apply prod_le_prod_of_subset_of_one_le₀ (show J ⊆ I from sdiff_subset)
    · intro r _
      have : 0 ≤ g r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    · intro r _ _
      have : 0 ≤ g r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith

end OddPerfect.FiveThirds
