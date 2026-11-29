module

public import OddPerfect.PerfectQuinticRestrictions
public import OddPerfect.PerfectQuinticRings
import Mathlib.Tactic.Ring

/-!
# The full polynomial restriction cokernel of the quintic charts

BRANCH_MAP: ROOT. Closure argument: Discharge the cohomological genus bound
needed by the public Faltings theorem for the fixed curve.

The scalar restrictions cover every Laurent monomial. Among the odd
coefficients, exactly the coefficients of u⁻¹ and u⁻² survive.
-/

public section
namespace OddPerfect.QuinticCech
open LaurentPolynomial Polynomial

variable (K : Type*) [Field K]

/-- Scalar part of the difference of the two polynomial chart restrictions. -/
noncomputable def scalarDifference :
    (Polynomial K × Polynomial K) →ₗ[K] LaurentPolynomial K :=
  (Polynomial.toLaurentAlg : Polynomial K →ₐ[K] LaurentPolynomial K).toLinearMap.coprod
    (-((invert (R:=K)).toLinearMap.comp Polynomial.toLaurentAlg.toLinearMap))

@[simp] theorem scalarDifference_apply (p q : Polynomial K) :
    scalarDifference K (p,q) = p.toLaurent - invert q.toLaurent := by
  simp [scalarDifference, sub_eq_add_neg]

theorem scalarDifference_surjective : Function.Surjective (scalarDifference K) := by
  intro v
  induction v using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p+q, by rw [map_add,hp,hq]⟩
  | C_mul_T n a =>
    by_cases h : 0 ≤ n
    · refine ⟨(Polynomial.C a * Polynomial.X^n.toNat,0), ?_⟩
      simp [Int.toNat_of_nonneg h]
    · have hn : 0 ≤ -n := by omega
      refine ⟨(0,-(Polynomial.C a * Polynomial.X^(-n).toNat)), ?_⟩
      simp [Int.toNat_of_nonneg hn]

/-- The inputs are an affine coefficient pair and an infinity coefficient pair.
The output consists of their scalar and odd Laurent differences. -/
noncomputable def fullDifference :
    ((Polynomial K × Polynomial K) × (Polynomial K × Polynomial K)) →ₗ[K]
      LaurentPolynomial K × LaurentPolynomial K where
  toFun z := (scalarDifference K (z.1.1,z.2.1), chartDifference K (z.1.2,z.2.2))
  map_add' x y := by
    exact Prod.ext (map_add (scalarDifference K) (x.1.1,x.2.1) (y.1.1,y.2.1))
      (map_add (chartDifference K) (x.1.2,x.2.2) (y.1.2,y.2.2))
  map_smul' r x := by
    exact Prod.ext (map_smul (scalarDifference K) r (x.1.1,x.2.1))
      (map_smul (chartDifference K) r (x.1.2,x.2.2))

@[simp] theorem fullDifference_apply (p q r s : Polynomial K) :
    fullDifference K ((p,q),(r,s)) =
      (p.toLaurent - invert r.toLaurent, q.toLaurent - T (-3) * invert s.toLaurent) := by
  change (scalarDifference K (p,r), chartDifference K (q,s)) = _
  rw [scalarDifference_apply, chartDifference_apply]

/-- The two obstruction coefficients are read from the odd Laurent part. -/
noncomputable def fullObstruction : (LaurentPolynomial K × LaurentPolynomial K) →ₗ[K] K × K :=
  (coefficients K).comp (LinearMap.snd K _ _)

@[simp] theorem fullObstruction_apply (f g : LaurentPolynomial K) :
    fullObstruction K (f,g) = (g.coeff (-1),g.coeff (-2)) := coefficients_apply K g

theorem fullObstruction_surjective : Function.Surjective (fullObstruction K) := by
  intro y
  obtain ⟨g,hg⟩ := coefficients_surjective K y
  exact ⟨(0,g),hg⟩

theorem range_fullDifference : LinearMap.range (fullDifference K) = LinearMap.ker (fullObstruction K) := by
  ext v
  obtain ⟨f,g⟩ := v
  change (∃ x, fullDifference K x = (f,g)) ↔ coefficients K g = 0
  rw [← LinearMap.mem_ker, ← chartSpan_eq_ker, ← range_chartDifference, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨⟨p,q⟩,⟨r,s⟩⟩,h⟩
    exact ⟨(q,s),congrArg Prod.snd h⟩
  · rintro ⟨⟨q,s⟩,hg⟩
    obtain ⟨⟨p,r⟩,hf⟩ := scalarDifference_surjective K f
    exact ⟨((p,q),(r,s)),Prod.ext hf hg⟩

/-- The full cokernel is K², with coordinates given by the odd Laurent
coefficients at -1 and -2. -/
noncomputable def fullCokernelEquiv :
    ((LaurentPolynomial K × LaurentPolynomial K) ⧸ LinearMap.range (fullDifference K)) ≃ₗ[K] K × K :=
  (Submodule.quotEquivOfEq _ _ (range_fullDifference K)).trans
    ((fullObstruction K).quotKerEquivOfSurjective (fullObstruction_surjective K))

@[simp] theorem fullCokernelEquiv_mk (f g : LaurentPolynomial K) :
    fullCokernelEquiv K (Submodule.Quotient.mk (f,g)) = (g.coeff (-1), g.coeff (-2)) := by
  simp only [fullCokernelEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, fullObstruction_apply]

theorem full_cokernel_finrank :
    Module.finrank K ((LaurentPolynomial K × LaurentPolynomial K) ⧸
      LinearMap.range (fullDifference K)) = 2 := by
  rw [(fullCokernelEquiv K).finrank_eq, Module.finrank_prod]
  simp

open OddPerfect.QuinticRings

/-- Difference of the two algebra homomorphisms into the quintic overlap,
regarded as a linear map over the ground field. -/
noncomputable def coordinateDifference : (A K × B K) →ₗ[K] W K :=
  (restrictA K).toLinearMap.coprod (-(restrictB K).toLinearMap)

@[simp] theorem coordinateDifference_apply (a : A K) (b : B K) :
    coordinateDifference K (a,b) = restrictA K a - restrictB K b := by
  simp [coordinateDifference, sub_eq_add_neg]

/-- The pair model is the coefficient representation of the actual chart
difference in the quadratic algebras. -/
theorem coordinateDifference_coordinates (a : A K) (b : B K) :
    ((coordinateDifference K (a,b)).re,(coordinateDifference K (a,b)).im) =
      fullDifference K ((a.re,a.im),(b.re,b.im)) := by
  have pos : Polynomial.aeval (T 1) =
      (Polynomial.toLaurentAlg : Polynomial K →ₐ[K] LaurentPolynomial K) :=
    Polynomial.algHom_ext (by simp)
  have neg : Polynomial.aeval (T (-1)) =
      (invert : LaurentPolynomial K ≃ₐ[K] LaurentPolynomial K).toAlgHom.comp Polynomial.toLaurentAlg :=
    Polynomial.algHom_ext (by simp)
  simp [pos,neg]

/-- The two odd Laurent coefficients of a section of the overlap algebra. -/
noncomputable def coordinateObstruction : W K →ₗ[K] K × K :=
  let imaginary : W K →ₗ[K] LaurentPolynomial K :=
    { toFun := fun w => w.im
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (coefficients K).comp imaginary

@[simp] theorem coordinateObstruction_apply (w : W K) :
    coordinateObstruction K w = (w.im.coeff (-1),w.im.coeff (-2)) := coefficients_apply K w.im

theorem coordinateObstruction_surjective : Function.Surjective (coordinateObstruction K) := by
  intro y
  obtain ⟨g,hg⟩ := coefficients_surjective K y
  exact ⟨⟨0,g⟩,hg⟩

theorem range_coordinateDifference :
    LinearMap.range (coordinateDifference K) = LinearMap.ker (coordinateObstruction K) := by
  ext w
  change (∃ ab, coordinateDifference K ab = w) ↔ coefficients K w.im = 0
  have pair : (w.re,w.im) ∈ LinearMap.range (fullDifference K) ↔ coefficients K w.im = 0 := by
    rw [range_fullDifference, LinearMap.mem_ker]
    rfl
  rw [← pair, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨((a.re,a.im),(b.re,b.im)),(coordinateDifference_coordinates K a b).symm⟩
  · rintro ⟨⟨⟨p,q⟩,⟨r,s⟩⟩,hh⟩
    let a : A K := ⟨p,q⟩
    let b : B K := ⟨r,s⟩
    have eq := (coordinateDifference_coordinates K a b).trans hh
    exact ⟨(a,b), QuadraticAlgebra.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)⟩

/-- Quotient of the full overlap algebra by the image of the actual linear
chart difference. -/
noncomputable def coordinateCokernelEquiv :
    (W K ⧸ LinearMap.range (coordinateDifference K)) ≃ₗ[K] K × K :=
  (Submodule.quotEquivOfEq _ _ (range_coordinateDifference K)).trans
    ((coordinateObstruction K).quotKerEquivOfSurjective (coordinateObstruction_surjective K))

@[simp] theorem coordinateCokernelEquiv_mk (w : W K) :
    coordinateCokernelEquiv K (Submodule.Quotient.mk w) =
      (w.im.coeff (-1), w.im.coeff (-2)) := by
  simp only [coordinateCokernelEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, coordinateObstruction_apply]

theorem coordinate_cokernel_finrank :
    Module.finrank K (W K ⧸ LinearMap.range (coordinateDifference K)) = 2 := by
  rw [(coordinateCokernelEquiv K).finrank_eq, Module.finrank_prod]
  simp

end OddPerfect.QuinticCech
