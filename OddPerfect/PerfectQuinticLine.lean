module

public import OddPerfect.PerfectQuinticScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import all OddPerfect.PerfectQuinticRings

/-!
# Projection of the quintic to the line glued from its two standard charts

BRANCH_MAP: ROOT. Discharge projectivity of the concrete curve over the number
field. The target here is defined by gluing two polynomial spectra with the
transition u ↦ u⁻¹.
-/

@[expose] public section
noncomputable section
universe u
namespace OddPerfect.QuinticLine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OddPerfect.QuinticRings LaurentPolynomial Polynomial
variable (K : Type u) [Field K]

abbrev chart := Spec (CommRingCat.of (Polynomial K))
abbrev torus := Spec (CommRingCat.of (LaurentPolynomial K))

abbrev positive : torus K ⟶ chart K := Spec.algebraMap (Polynomial K) (LaurentPolynomial K)
abbrev inversion : torus K ≅ torus K :=
  Scheme.Spec.mapIso ((invert (R:=K)).toRingEquiv.toCommRingCatIso.op)
abbrev negative : torus K ⟶ chart K := (inversion K).hom ≫ positive K

instance : IsOpenImmersion (positive K) :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial K)

abbrev transition : Bool → (torus K ⟶ chart K)
  | false => positive K
  | true => negative K
abbrev diagram := WidePushoutShape.wideSpan (torus K) (fun _ : Bool => chart K) (transition K)

instance {i j : WidePushoutShape Bool} (f : i ⟶ j) : IsOpenImmersion ((diagram K).map f) := by
  cases f with
  | id i => change IsOpenImmersion (𝟙 _); infer_instance
  | init b => cases b
              · exact inferInstanceAs (IsOpenImmersion (positive K))
              · exact inferInstanceAs (IsOpenImmersion ((inversion K).hom ≫ positive K))

/-- The line with its two affine charts identified by inversion on the torus. -/
def model : Scheme.{u} := colimit (diagram K)
abbrev chartι (b : Bool) : chart K ⟶ model K := colimit.ι (diagram K) (some b)
instance (b : Bool) : IsOpenImmersion (chartι K b) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (diagram K) (some b)))

/-- The two coordinate projections forget the square root. -/
abbrev projection : (b : Bool) → (QuinticScheme.chart K b ⟶ chart K)
  | false => Spec.algebraMap (Polynomial K) (A K)
  | true => Spec.algebraMap (Polynomial K) (B K)

theorem projection_isFinite (b : Bool) : IsFinite (projection K b) := by
  cases b <;> apply (IsFinite.SpecMap_iff _).mpr <;> apply RingHom.finite_algebraMap.mpr <;>
    infer_instance

abbrev torusProjection : QuinticScheme.overlap K ⟶ torus K :=
  Spec.algebraMap (LaurentPolynomial K) (W K)

theorem transition_projection (b : Bool) :
    QuinticScheme.transition K b ≫ projection K b = torusProjection K ≫ transition K b := by
  cases b
  · change QuinticScheme.toAffine K ≫ Spec.algebraMap _ _ = torusProjection K ≫ positive K
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro v
    change restrictA K (QuadraticAlgebra.C v) = QuadraticAlgebra.C (toLaurent v)
    apply QuadraticAlgebra.ext <;> simp [aeval_one_eq]
  · change QuinticScheme.toInfinity K ≫ Spec.algebraMap _ _ =
      torusProjection K ≫ (inversion K).hom ≫ positive K
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro v
    change restrictB K (QuadraticAlgebra.C v) = QuadraticAlgebra.C (invert (toLaurent v))
    apply QuadraticAlgebra.ext <;> simp [aeval_neg_eq]

theorem projection_compat (b : Bool) :
    QuinticScheme.transition K b ≫ (projection K b ≫ chartι K b) =
    torusProjection K ≫ colimit.ι (diagram K) none := by
  rw [← Category.assoc, transition_projection, Category.assoc]
  exact congrArg (torusProjection K ≫ ·) (WidePushout.arrow_ι (transition K) b)

/-- The coordinate projections agree under inversion and descend to the curve. -/
def fromQuintic : QuinticScheme.model K ⟶ model K :=
  WidePushout.desc (torusProjection K ≫ colimit.ι (diagram K) none)
    (fun b => projection K b ≫ chartι K b) (projection_compat K)

@[reassoc (attr := simp)] theorem chartι_fromQuintic (b : Bool) :
    QuinticScheme.chartι K b ≫ fromQuintic K = projection K b ≫ chartι K b :=
  WidePushout.ι_desc (QuinticScheme.transition K) _ _ (projection_compat K) b

/-- The two polynomial charts jointly cover the glued line. -/
theorem jointly_surjective (x : model K) : ∃ b : Bool, ∃ y : chart K, chartι K b y=x := by
  obtain ⟨i,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (diagram K) x
  cases i with
  | none =>
    refine ⟨false,positive K y,?_⟩
    rw [← Scheme.Hom.comp_apply]
    exact (congrArg (fun f : torus K ⟶ model K => f y)
      (WidePushout.arrow_ι (transition K) false)).trans hy
  | some b => exact ⟨b,y,hy⟩

def openCover : (model K).OpenCover where
  I₀ := Bool
  X := fun _ => chart K
  f := chartι K
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨jointly_surjective K,fun _ => inferInstance⟩

private theorem cross_meet {b c : Bool} (hne : b ≠ c) (x y : chart K)
    (eq : chartι K b x=chartι K c y) :
    ∃ w : torus K, transition K b w=x ∧ transition K c w=y := by
  obtain ⟨i,f,g,w,hx,hy⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram K)
    (i:=some b) (j:=some c)).mp eq
  cases f with
  | id => cases g; exact False.elim (hne rfl)
  | init => cases g; exact ⟨w,hx,hy⟩

private theorem line_torus_range (b : Bool) :
    Set.range (transition K b) = (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K)).carrier := by
  have h := PrimeSpectrum.localization_away_comap_range (LaurentPolynomial K) (Polynomial.X : Polynomial K)
  cases b
  · exact h
  · refine Eq.trans (b:=Set.range (positive K)) ?_ h
    change Set.range ((inversion K).hom ≫ positive K) = Set.range (positive K)
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(inversion K).hom x,rfl⟩
    · rintro ⟨x,rfl⟩
      refine ⟨(inversion K).inv x,?_⟩
      change positive K ((inversion K).hom ((inversion K).inv x)) = positive K x
      apply congrArg (positive K)
      exact congrArg (fun f : torus K ⟶ torus K => f x) (inversion K).inv_hom_id

private theorem torus_preimage (b : Bool) (x : QuinticScheme.chart K b) :
    projection K b x ∈ Set.range (transition K b) ↔
      x ∈ Set.range (QuinticScheme.transition K b) := by
  rw [line_torus_range]
  cases b
  · change _ ↔ x ∈ Set.range (PrimeSpectrum.comap (algebraMap (A K) (W K)))
    rw [PrimeSpectrum.localization_away_comap_range (W K) (QuadraticAlgebra.C Polynomial.X : A K)]
    rfl
  · change _ ↔ x ∈ Set.range (PrimeSpectrum.comap (algebraMap (B K) (W K)))
    rw [PrimeSpectrum.localization_away_comap_range (W K) (QuadraticAlgebra.C Polynomial.X : B K)]
    rfl

/-- Each standard chart of the target pulls back to the corresponding entire
quintic chart. -/
theorem projection_isPullback (b : Bool) : IsPullback (projection K b)
    (QuinticScheme.chartι K b) (chartι K b) (fromQuintic K) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (chartι_fromQuintic K b)
  ext z
  change (∃ y : chart K, chartι K b y = fromQuintic K z) ↔
    ∃ x : QuinticScheme.chart K b, QuinticScheme.chartι K b x = z
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨c,x,rfl⟩ := QuinticScheme.jointly_surjective K z
    by_cases eq : c=b
    · subst b; exact ⟨x,rfl⟩
    · have hc := congrArg (fun f : QuinticScheme.chart K c ⟶ model K => f x)
          (chartι_fromQuintic K c)
      obtain ⟨l,hl,_⟩ := cross_meet K eq (projection K c x) y (hc.symm.trans hy.symm)
      obtain ⟨w,hw⟩ := (torus_preimage K c x).mp ⟨l,hl⟩
      refine ⟨QuinticScheme.transition K b w,?_⟩
      rw [← hw]
      exact congrArg (fun f : QuinticScheme.overlap K ⟶ QuinticScheme.model K => f w)
        ((WidePushout.arrow_ι (QuinticScheme.transition K) b).trans
          (WidePushout.arrow_ι (QuinticScheme.transition K) c).symm)
  · rintro ⟨x,rfl⟩
    exact ⟨projection K b x,(congrArg (fun f : QuinticScheme.chart K b ⟶ model K => f x)
      (chartι_fromQuintic K b)).symm⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The quintic is finite over the line glued from the two polynomial charts. -/
theorem fromQuintic_isFinite : IsFinite (fromQuintic K) := by
  apply IsZariskiLocalAtTarget.of_openCover (openCover K)
  intro b
  change IsFinite (pullback.snd (fromQuintic K) (chartι K b))
  have pb := (projection_isPullback K b).flip
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=@IsFinite) pb.isoPullback.hom,
    pb.isoPullback_hom_snd]
  exact projection_isFinite K b

theorem transition_over (b : Bool) :
    transition K b ≫ Spec.algebraMap K (Polynomial K) = Spec.algebraMap K (LaurentPolynomial K) := by
  have pos : positive K ≫ Spec.algebraMap K (Polynomial K) = Spec.algebraMap K (LaurentPolynomial K) := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (toLaurentAlg : Polynomial K →ₐ[K] LaurentPolynomial K).comp_algebraMap
  cases b
  · exact pos
  · change ((inversion K).hom ≫ positive K) ≫ _ = _
    rw [Category.assoc, pos]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (invert (R:=K)).symm.toAlgHom.comp_algebraMap

/-- Structure morphism of the glued line over the coefficient field. -/
def toBase : model K ⟶ Spec (CommRingCat.of K) :=
  WidePushout.desc (Spec.algebraMap K (LaurentPolynomial K)) (fun _ => Spec.algebraMap K (Polynomial K))
    (transition_over K)

@[reassoc (attr := simp)] theorem chartι_toBase (b : Bool) :
    chartι K b ≫ toBase K = Spec.algebraMap K (Polynomial K) :=
  WidePushout.ι_desc (transition K) _ _ (transition_over K) b

/-- The finite map is a morphism over K. -/
theorem fromQuintic_toBase : fromQuintic K ≫ toBase K = QuinticScheme.toBase K := by
  apply (QuinticScheme.openCover K).hom_ext _ _ fun b => ?_
  change Bool at b
  change QuinticScheme.chartι K b ≫ fromQuintic K ≫ toBase K =
    QuinticScheme.chartι K b ≫ QuinticScheme.toBase K
  rw [chartι_fromQuintic_assoc,chartι_toBase,QuinticScheme.chartι_toBase]
  cases b
  · change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
  · change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1

end OddPerfect.QuinticLine
end
