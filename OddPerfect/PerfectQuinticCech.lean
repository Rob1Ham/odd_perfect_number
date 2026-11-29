module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum

/-!
# Two missing Laurent coefficients in the quintic double-cover calculation

BRANCH_MAP: ROOT. Closure argument: Discharge the cohomological genus bound
needed to apply the public Faltings theorem to the fixed curve V²=4U⁵−3.

The calculation here concerns the Laurent overlap of the odd summand.
Its generators have exponents at least zero on one side and at most minus
three on the other. Identifying this quotient with scheme cohomology
requires a separate comparison.
-/

public section
namespace OddPerfect.QuinticCech

variable (K : Type*) [Field K]

/-- The span of the monomials supplied by the two sets of chart exponents. -/
noncomputable def chartSpan : Submodule K (LaurentPolynomial K) :=
  Submodule.span K (LaurentPolynomial.T '' {n : ℤ | 0 ≤ n ∨ n ≤ -3})

/-- Coordinates at the two exponents that neither chart supplies. -/
noncomputable def coefficients : LaurentPolynomial K →ₗ[K] K × K where
  toFun p := (p.coeff (-1), p.coeff (-2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coefficients_apply (p : LaurentPolynomial K) :
    coefficients K p = (p.coeff (-1), p.coeff (-2)) := by rfl

theorem mem_chartSpan_iff (p : LaurentPolynomial K) :
    p ∈ chartSpan K ↔ p.coeff (-1) = 0 ∧ p.coeff (-2) = 0 := by
  change p ∈ Submodule.span K ((fun n : ℤ => AddMonoidAlgebra.single n (1:K)) ''
    {n : ℤ | 0 ≤ n ∨ n ≤ -3}) ↔ _
  rw [← AddMonoidAlgebra.supported_eq_span_single, AddMonoidAlgebra.mem_supported']
  constructor
  · intro h
    exact ⟨h (-1) (by decide), h (-2) (by decide)⟩
  · intro h n hn
    change ¬(0 ≤ n ∨ n ≤ -3) at hn
    rcases (show n = -1 ∨ n = -2 by omega) with rfl|rfl
    · exact h.1
    · exact h.2

theorem chartSpan_eq_ker : chartSpan K = LinearMap.ker (coefficients K) := by
  ext p
  rw [mem_chartSpan_iff, LinearMap.mem_ker]
  change _ ↔ (p.coeff (-1), p.coeff (-2)) = (0,0)
  simp only [Prod.mk.injEq]

theorem coefficients_surjective : Function.Surjective (coefficients K) := by
  rintro ⟨a,b⟩
  refine ⟨a • LaurentPolynomial.T (-1) + b • LaurentPolynomial.T (-2), ?_⟩
  rw [coefficients_apply]
  apply Prod.ext <;> simp

/-- The overlap modulo both chart spans is a two-dimensional vector space,
with coordinates given by the coefficients at -1 and -2 respectively. -/
noncomputable def quotientEquiv : (LaurentPolynomial K ⧸ chartSpan K) ≃ₗ[K] K × K :=
  (Submodule.quotEquivOfEq _ _ (chartSpan_eq_ker K)).trans
    ((coefficients K).quotKerEquivOfSurjective (coefficients_surjective K))

@[simp] theorem quotientEquiv_mk (p : LaurentPolynomial K) :
    quotientEquiv K (Submodule.Quotient.mk p) = (p.coeff (-1), p.coeff (-2)) := by
  simp only [quotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, coefficients_apply]

@[simp] theorem quotientEquiv_T_neg_one :
    quotientEquiv K (Submodule.Quotient.mk (LaurentPolynomial.T (-1))) = (1,0) := by
  simp

@[simp] theorem quotientEquiv_T_neg_two :
    quotientEquiv K (Submodule.Quotient.mk (LaurentPolynomial.T (-2))) = (0,1) := by
  simp

theorem quotient_finrank : Module.finrank K (LaurentPolynomial K ⧸ chartSpan K) = 2 := by
  rw [(quotientEquiv K).finrank_eq, Module.finrank_prod]
  simp

end OddPerfect.QuinticCech
