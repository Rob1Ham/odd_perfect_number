module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The affine charts of the homogeneous projective line

BRANCH_MAP: ROOT. Discharge projectivity of the concrete quintic over the
number field. On either standard chart, specializing one variable to one gives
the univariate polynomial ring. Homogenizing a polynomial gives its inverse.
-/

@[expose] public section
noncomputable section
universe u
namespace OddPerfect.QuinticProj
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev coord := MvPolynomial (Fin 2) K
abbrev grading := MvPolynomial.homogeneousSubmodule (Fin 2) K
variable (e : Fin 2 ≃ Fin 2)

abbrev variableOne : coord K := MvPolynomial.X (e 1)
abbrev chartRing := HomogeneousLocalization.Away (grading K) (variableOne K e)

lemma variableOne_mem : variableOne K e ∈ grading K 1 := MvPolynomial.isHomogeneous_X K _

/-- Set one homogeneous coordinate equal to one and the other equal to X. -/
def specialize : coord K →+* Polynomial K :=
  ((MvPolynomial.aeval ![Polynomial.X, 1]).comp (MvPolynomial.rename e.symm)).toRingHom

@[simp] lemma specialize_variable : specialize K e (variableOne K e) = 1 := by
  simp [specialize, variableOne]

/-- Dehomogenization on the degree-zero homogeneous localization. -/
def dehom : chartRing K e →+* Polynomial K :=
  (Localization.awayLift (specialize K e) (variableOne K e) (by simp)).comp
    (algebraMap (chartRing K e) (Localization.Away (variableOne K e)))

@[simp] lemma dehom_mk (n : ℕ) (a : coord K) (ha : a ∈ grading K (n • 1)) :
    dehom K e (Away.mk (grading K) (variableOne_mem K e) n a ha) = specialize K e a := by
  change Localization.awayLift (specialize K e) (variableOne K e) (by simp) (Away.mk (grading K) (variableOne_mem K e) n a ha).val = _
  rw [Away.val_mk, Localization.awayLift_mk (v:=1) (hv:=by simp)]
  simp

theorem dehom_bijective : Function.Bijective (dehom K e) := by
  constructor
  · apply (injective_iff_map_eq_zero (dehom K e)).mpr
    intro z hz
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective (grading K) (variableOne_mem K e) z
    rw [dehom_mk] at hz
    have ha' : a.IsHomogeneous n := by simpa [MvPolynomial.mem_homogeneousSubmodule] using ha
    have hr : (MvPolynomial.rename e.symm a).IsHomogeneous n :=
      MvPolynomial.IsHomogeneous.rename_isHomogeneous ha'
    have hzero := Polynomial.homogenize_eq_of_isHomogeneous hr hz
    have a0 : a = 0 := by
      apply (MvPolynomial.rename_injective e.symm e.symm.injective)
      simpa using hzero.symm
    subst a
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.val_zero, Localization.mk_zero]
  · intro p
    let a : coord K := MvPolynomial.rename e (p.homogenize p.natDegree)
    have ha : a ∈ grading K (p.natDegree • 1) := by
      simpa [MvPolynomial.mem_homogeneousSubmodule, a] using
        (MvPolynomial.IsHomogeneous.rename_isHomogeneous (f:=e) (p.isHomogeneous_homogenize (n:=p.natDegree)))
    refine ⟨Away.mk (grading K) (variableOne_mem K e) p.natDegree a ha,?_⟩
    rw [dehom_mk]
    change MvPolynomial.aeval ![Polynomial.X, 1] (MvPolynomial.rename e.symm a) = p
    simp [a,MvPolynomial.rename_rename]

/-- The standard affine chart ring has polynomial coordinate X. -/
def chartRingEquiv : chartRing K e ≃+* Polynomial K := RingEquiv.ofBijective _ (dehom_bijective K e)

/-- Either of the two actual basic opens of Proj is the affine polynomial spectrum. -/
def basicOpenIsoPolynomial : (Proj.basicOpen (grading K) (variableOne K e)).toScheme ≅
    Spec (CommRingCat.of (Polynomial K)) :=
  Proj.basicOpenIsoSpec (grading K) (variableOne K e) (variableOne_mem K e) Nat.zero_lt_one ≪≫
    Scheme.Spec.mapIso (chartRingEquiv K e).toCommRingCatIso.symm.op

/-- The other-coordinate ratio is the affine parameter on either chart. -/
theorem dehom_ratio : dehom K e (Away.isLocalizationElem (variableOne_mem K e)
    (MvPolynomial.isHomogeneous_X K (e 0))) = Polynomial.X := by
  simp [Away.isLocalizationElem, specialize]

/-- The irrelevant ideal is contained in the ideal spanned by the two variables. -/
theorem irrelevant_le_span_variables : (HomogeneousIdeal.irrelevant (grading K)).toIdeal ≤
    Ideal.span (Set.range (MvPolynomial.X : Fin 2 → coord K)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi a ha
  change a.IsHomogeneous i at ha
  change a ∈ MvPolynomial.idealOfVars (Fin 2) K
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 2) K), MvPolynomial.mem_pow_idealOfVars_iff]
  intro d hd
  have eq := ha (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, eq]
  omega

/-- The two coordinate variables give an actual open cover of the projective spectrum. -/
def standardCover : (Proj (grading K)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (grading K) MvPolynomial.X
    (fun i => MvPolynomial.isHomogeneous_X K i) (fun _ => Nat.zero_lt_one)
    (irrelevant_le_span_variables K)

end OddPerfect.QuinticProj
end
