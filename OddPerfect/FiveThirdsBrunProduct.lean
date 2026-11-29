module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

/-!
# Error from truncating a finite Euler product

BRANCH_MAP: ROOT. Closure argument: Bound the eligible ordinary prime count
by a convergent reciprocal sieve, so every exact-five two-high candidate
intersects a fixed finite set of ordinary bases.

A discarded monomial indexed by a set of size at least `k+1` occurs with
weight at least `2^(k+1)` in the product with factors `1+2*g i`.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

/-- Absolute error from retaining the terms of degree at most `k` in the
expansion of a finite product. The weights may be any nonnegative elements
of a linearly ordered field. -/
theorem finite_euler_product_truncation {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (I : Finset ι) (g : ι → K)
    (hg : ∀ i ∈ I, 0 ≤ g i) (k : ℕ) :
    |(∏ i ∈ I, (1 - g i)) -
      ∑ D ∈ I.powerset with D.card ≤ k, (-1 : K)^D.card * ∏ i ∈ D, g i| ≤
      (∏ i ∈ I, (1 + 2 * g i)) / (2 : K)^(k+1) := by
  classical
  let w (D : Finset ι) := ∏ i ∈ D, g i
  let signed (D : Finset ι) := (-1 : K)^D.card * w D
  let tail := I.powerset.filter fun D => ¬D.card ≤ k
  have hw {D : Finset ι} (hD : D ∈ I.powerset) : 0 ≤ w D :=
    prod_nonneg fun i hi => hg i (mem_powerset.mp hD hi)
  have full : (∏ i ∈ I, (1 - g i)) = ∑ D ∈ I.powerset, signed D := by
    simpa only [signed, w, prod_const_one, mul_one] using
      prod_sub (fun _ : ι => (1 : K)) g I
  have major : (∏ i ∈ I, (1 + 2 * g i)) =
      ∑ D ∈ I.powerset, (2 : K)^D.card * w D := by
    simp only [prod_one_add, prod_mul_distrib, prod_const, w]
  have discard : (∏ i ∈ I, (1 - g i)) -
      (∑ D ∈ I.powerset with D.card ≤ k, signed D) = ∑ D ∈ tail, signed D := by
    rw [full, sub_eq_iff_eq_add, add_comm]
    exact (sum_filter_add_sum_filter_not I.powerset (fun D => D.card ≤ k) signed).symm
  change |(∏ i ∈ I, (1 - g i)) -
    (∑ D ∈ I.powerset with D.card ≤ k, signed D)| ≤ _
  rw [discard, major]
  calc
    _ ≤ ∑ D ∈ tail, |signed D| := abs_sum_le_sum_abs signed tail
    _ = ∑ D ∈ tail, w D := by
      apply sum_congr rfl
      intro D hD
      simp [signed, abs_mul, abs_pow, abs_of_nonneg (hw (mem_filter.mp hD).1)]
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity : (0 : K) < 2^(k+1))).mpr
      rw [sum_mul]
      calc
        _ ≤ ∑ D ∈ tail, (2 : K)^D.card * w D := by
          apply sum_le_sum
          intro D hD
          rw [mul_comm]
          have hcard := (mem_filter.mp hD).2
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by exact one_le_two : (1 : K) ≤ 2) (by omega))
            (hw (mem_filter.mp hD).1)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun D hD _ => mul_nonneg (by positivity) (hw hD)

end OddPerfect.FiveThirds
