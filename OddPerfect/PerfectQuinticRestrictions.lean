module

public import OddPerfect.PerfectQuinticCech
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Prod
import all OddPerfect.PerfectQuinticCech
import Mathlib.Tactic.Ring

/-!
# Polynomial restrictions in the odd summand of the quintic overlap

BRANCH_MAP: ROOT. Closure argument: Discharge the cohomological genus bound
needed to apply the public Faltings theorem to the fixed curve V²=4U⁵−3.

The polynomial difference sends (P,Q) to P(u)−u⁻³Q(u⁻¹). Its image is
exactly the span used in the Laurent quotient calculation.
-/

public section
namespace OddPerfect.QuinticCech
open LaurentPolynomial Polynomial
variable (K : Type*) [Field K]

/-- Substitute u^e into a polynomial and multiply the result by u^d. -/
noncomputable def polynomialChart (d e : ℤ) : Polynomial K →ₗ[K] LaurentPolynomial K :=
  (LinearMap.mulLeft K (T d)).comp (Polynomial.aeval (T e)).toLinearMap

theorem polynomialChart_monomial (d e : ℤ) (n : ℕ) (a : K) :
    polynomialChart K d e (Polynomial.monomial n a) = a • T (d+(n:ℤ)*e) := by
  change T d * Polynomial.aeval (T e) (Polynomial.monomial n a) = _
  rw [Polynomial.aeval_monomial, T_pow, T_add, Algebra.smul_def]
  ring

/-- The image of a polynomial chart consists of the span of precisely the
monomials in its arithmetic progression of exponents. -/
theorem range_polynomialChart (d e : ℤ) :
    LinearMap.range (polynomialChart K d e) =
      Submodule.span K (Set.range fun n : ℕ => (T (d+(n:ℤ)*e) : LaurentPolynomial K)) := by
  apply le_antisymm
  · rintro p ⟨h,rfl⟩
    induction h using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | monomial n a =>
      rw [polynomialChart_monomial]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro p ⟨n,rfl⟩
    exact ⟨Polynomial.monomial n 1, by rw [polynomialChart_monomial, one_smul]⟩

/-- The difference of the two polynomial restrictions on the odd coefficient. -/
noncomputable def chartDifference : (Polynomial K × Polynomial K) →ₗ[K] LaurentPolynomial K :=
  (polynomialChart K 0 1).coprod (-(polynomialChart K (-3) (-1)))

theorem chartDifference_apply (p q : Polynomial K) :
    chartDifference K (p,q) = p.toLaurent - T (-3) * invert q.toLaurent := by
  have pos : Polynomial.aeval (T 1) = (Polynomial.toLaurentAlg : Polynomial K →ₐ[K] LaurentPolynomial K) :=
    Polynomial.algHom_ext (by simp)
  have neg : Polynomial.aeval (T (-1)) =
      (invert : LaurentPolynomial K ≃ₐ[K] LaurentPolynomial K).toAlgHom.comp Polynomial.toLaurentAlg :=
    Polynomial.algHom_ext (by simp)
  change T 0 * Polynomial.aeval (T 1) p + -(T (-3) * Polynomial.aeval (T (-1)) q) = _
  simp [pos,neg,sub_eq_add_neg]

theorem range_chartDifference : LinearMap.range (chartDifference K) = chartSpan K := by
  rw [chartDifference, LinearMap.range_coprod, LinearMap.range_neg,
    range_polynomialChart, range_polynomialChart, ← Submodule.span_union]
  unfold chartSpan
  congr 1
  ext p
  constructor
  · rintro (⟨n,rfl⟩|⟨n,rfl⟩)
    · exact ⟨_, Or.inl (by simp), rfl⟩
    · exact ⟨_, Or.inr (by simp), rfl⟩
  · rintro ⟨z,hz,rfl⟩
    rcases hz with hz|hz
    · left
      refine ⟨z.toNat, ?_⟩
      apply congrArg (fun n : ℤ => (T n : LaurentPolynomial K))
      simp only [Int.toNat_of_nonneg hz, mul_one, zero_add]
    · right
      refine ⟨(-3-z).toNat,?_⟩
      apply congrArg (fun n : ℤ => (T n : LaurentPolynomial K))
      have hz' : 0 ≤ -3-z := by omega
      rw [Int.toNat_of_nonneg hz']
      ring

/-- Membership as an explicit sum of the two polynomial chart images. -/
theorem mem_chartSpan_iff_polynomial_sum (f : LaurentPolynomial K) :
    f ∈ chartSpan K ↔ ∃ p q : Polynomial K,
      p.toLaurent + T (-3) * invert q.toLaurent = f := by
  rw [← range_chartDifference]
  constructor
  · rintro ⟨⟨p,q⟩, rfl⟩
    exact ⟨p,-q, by simp [chartDifference_apply, sub_eq_add_neg]⟩
  · rintro ⟨p,q,rfl⟩
    exact ⟨(p,-q), by simp [chartDifference_apply]⟩

/-- The quotient by the actual difference of the polynomial restrictions
has dimension two over every field. -/
theorem polynomial_chart_cokernel_finrank :
    Module.finrank K (LaurentPolynomial K ⧸ LinearMap.range (chartDifference K)) = 2 := by
  rw [range_chartDifference, quotient_finrank]

end OddPerfect.QuinticCech
