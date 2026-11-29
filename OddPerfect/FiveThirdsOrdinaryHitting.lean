module

public import OddPerfect.FiveThirdsSieveAvoidance
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import all OddPerfect.FiveThirdsThreeHighClosure
import all OddPerfect.PomeranceAbundancy
import Mathlib.Data.Rat.BigOperators

/-!
# A finite set meeting every two-high candidate

BRANCH_MAP: ROOT. Closure argument: A summable common majorant for the
reciprocals of ordinary prime bases gives a finite set meeting every
two-high candidate, uniformly in the exponents and in the high supplier.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

/-- The whole ordinary support must supply a definite reciprocal mass. -/
theorem FiveThirdsSupplierChain.ordinary_reciprocal_floor {N p : ℕ} (c : FiveThirdsSupplierChain N p) :
    (111/1111:ℚ) < ∑ x∈forkOrdinary N p,(x:ℚ)⁻¹ := by
  let X := forkOrdinary N p
  have prime (x : ℕ) (hx : x∈X) := (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hx).1).one_lt
  have floor : (1111/1000:ℚ) < ∏ x∈X,primeAbundancyLimit x := c.ordinary_index_gt.trans_le
    (prod_le_prod₀ (fun x _ => zero_le_one.trans (one_le_componentAbundancy x 2))
      (fun x hx => comp_le_lim (prime x hx)))
  have cut := product_one_sub_errors X (fun x => (x:ℚ)⁻¹) (fun x hx => inverse_mem_unit (prime x hx))
  have cancel : (∏ x∈X,primeAbundancyLimit x)*(∏ x∈X,(1-(x:ℚ)⁻¹))=1 := by
    rw [←prod_mul_distrib]
    exact prod_eq_one (fun x hx => limit_mul_inverse (prime x hx))
  by_contra! high
  change (∑x∈X,(x:ℚ)⁻¹)≤_ at high
  have low : (1000/1111:ℚ) ≤ ∏x∈X,(1-(x:ℚ)⁻¹) := by linarith
  have upper := mul_le_mul_of_nonneg_left low ((by norm_num : (0:ℚ)≤1111/1000).trans floor.le)
  rw [cancel] at upper
  linarith

/-- A summable envelope yields one finite hitting set for all chains at
once. Only its values at actual ordinary bases need to dominate 1/x. -/
theorem exists_finite_ordinary_hitting_set {w : ℕ → ℝ} (hw : Summable w)
    (major : ∀ (N p : ℕ), FiveThirdsSupplierChain N p →
      ∀ x∈forkOrdinary N p,(x:ℝ)⁻¹ ≤ w x) :
    ∃ S : Finset ℕ, ∀ (N p : ℕ), FiveThirdsSupplierChain N p →
      ∃ x∈forkOrdinary N p, x∈S := by
  obtain ⟨S,small⟩ := summable_iff_vanishing_norm.mp hw (111/1111) (by norm_num)
  refine ⟨S,fun N p c => ?_⟩
  by_contra! miss
  have sep : Disjoint (forkOrdinary N p) S := disjoint_left.mpr (by intro x hx; exact miss x hx)
  have mass : (111/1111:ℝ) < ∑x∈forkOrdinary N p,(x:ℝ)⁻¹ := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr c.ordinary_reciprocal_floor
    push_cast at h
    exact h
  have lower := mass.trans_le (sum_le_sum (major N p c))
  exact (not_lt_of_ge (lower.trans_le (le_abs_self _)).le) (by simpa [Real.norm_eq_abs] using small _ sep)

/-- A common upper bound on the least ordinary prime follows from convergence
of the reciprocal series for the six-class sieve. -/
theorem exists_bounded_ordinary_of_summable
    (hs : Summable ({x : ℕ | squareSieveAdmissible x}.indicator (fun x => (x:ℝ)⁻¹))) :
    ∃ B : ℕ, ∀ (N p : ℕ), FiveThirdsSupplierChain N p →
      ∃ x∈forkOrdinary N p, x≤B := by
  obtain ⟨S,meet⟩ := exists_finite_ordinary_hitting_set hs (by
    intro N p c x hx
    have ok : x ∈ {n : ℕ | squareSieveAdmissible n} := c.ordinary_square_sieve_admissible hx
    simp only [Set.indicator_of_mem ok, le_refl])
  refine ⟨S.sup id,fun N p c => ?_⟩
  obtain ⟨x,mem,hit⟩ := meet N p c
  exact ⟨x,mem,le_sup (f:=id) hit⟩

end OddPerfect.FiveThirds
