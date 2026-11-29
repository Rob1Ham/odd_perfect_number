module

public import OddPerfect.PerfectQuinticProjOverlap
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Properness of the quintic over its coefficient field

BRANCH_MAP: ROOT. Discharge the properness hypothesis for the concrete curve
over the number field. The finite projection lands in the actual homogeneous
projective line and respects its structure morphism over the field.
-/

@[expose] public section
noncomputable section
universe u
namespace OddPerfect.QuinticProj
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The coefficient field embeds as the homogeneous polynomials of degree zero. -/
def baseToZero : K →+* grading K 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_mul' x y := Subtype.ext (map_mul _ x y)

theorem baseToZero_bijective : Function.Bijective (baseToZero K) := by
  refine ⟨fun x y h => MvPolynomial.C_injective (Fin 2) K (congrArg Subtype.val h), fun z => ?_⟩
  refine ⟨z.1.coeff 0,Subtype.ext ?_⟩
  exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr z.2)).symm

def zeroEquiv : K ≃+* grading K 0 := RingEquiv.ofBijective _ (baseToZero_bijective K)

theorem coord_finiteType : Algebra.FiniteType (grading K 0) (coord K) := by
  classical
  let vars : Finset (coord K) := Finset.univ.image (MvPolynomial.X : Fin 2 → coord K)
  refine ⟨⟨vars, eq_top_iff.mpr ?_⟩⟩
  intro p hpTop
  clear hpTop
  induction p using MvPolynomial.induction_on with
  | C c => exact (Algebra.adjoin (grading K 0) (vars : Set (coord K))).algebraMap_mem (baseToZero K c)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp =>
    apply mul_mem hp
    exact Algebra.subset_adjoin (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

abbrev baseSpecIso : Spec (CommRingCat.of (grading K 0)) ≅ Spec (CommRingCat.of K) :=
  Scheme.Spec.mapIso (zeroEquiv K).toCommRingCatIso.op

/-- The usual structure map from the binary-polynomial projective spectrum to Spec K. -/
def projectiveToBase : Proj (grading K) ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (grading K) ≫ (baseSpecIso K).hom

theorem projectiveToBase_isProper : IsProper (projectiveToBase K) := by
  let := coord_finiteType K
  unfold projectiveToBase
  infer_instance

private theorem gradedConstant (b : Bool) (c : K) :
    fromZeroRingHom (grading K) _ (baseToZero K c) = constantFrac K b c := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (MvPolynomial.C c) (1 : Submonoid.powers (den K b)) =
    (constantFrac K b c).val
  simp [constantFrac]
  rfl

theorem chartMap_toBase (b : Bool) : chartMap K b ≫ projectiveToBase K =
    Spec.algebraMap K (Polynomial K) := by
  change ((chartSpecIso K b).hom ≫ basicι K b) ≫ Proj.toSpecZero (grading K) ≫ (baseSpecIso K).hom = _
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc]
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change dehom K (order b) (fromZeroRingHom (grading K) _ (baseToZero K c)) = Polynomial.C c
  rw [gradedConstant K b c,dehom_constant]

theorem toProj_over : toProj K ≫ projectiveToBase K = QuinticLine.toBase K := by
  apply (QuinticLine.openCover K).hom_ext _ _ fun b => ?_
  change Bool at b
  change QuinticLine.chartι K b ≫ toProj K ≫ projectiveToBase K = QuinticLine.chartι K b ≫ QuinticLine.toBase K
  rw [chartι_toProj_assoc,QuinticLine.chartι_toBase,← Category.assoc]
  exact chartMap_toBase K b

/-- The finite quintic projection is over the original coefficient field. -/
theorem quinticProjection_over :
    quinticProjection K ≫ projectiveToBase K = QuinticScheme.toBase K := by
  change (QuinticLine.fromQuintic K ≫ toProj K) ≫ projectiveToBase K = _
  rw [Category.assoc,toProj_over,QuinticLine.fromQuintic_toBase]

/-- The concrete glued quintic is proper over every coefficient field. -/
theorem quintic_isProper : IsProper (QuinticScheme.toBase K) := by
  rw [← quinticProjection_over]
  let := quinticProjection_isFinite K
  let := projectiveToBase_isProper K
  infer_instance

end OddPerfect.QuinticProj
end
