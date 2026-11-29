module

public import OddPerfect.PerfectQuinticDehomogenization
public import OddPerfect.PerfectQuinticLine
import all OddPerfect.PerfectQuinticLine
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Identifying the inversion on the two standard projective-line charts

BRANCH_MAP: ROOT. Discharge projectivity of the concrete quintic over the number
field. Evaluation of homogeneous fractions on the Laurent chart gives the
compatibility needed to map the glued polynomial line to Proj.
-/

@[expose] public section
noncomputable section
universe u
namespace OddPerfect.QuinticProj
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization LaurentPolynomial
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev order : Bool → (Fin 2 ≃ Fin 2)
  | false => Equiv.refl _
  | true => Equiv.swap 0 1

abbrev den (b : Bool) := variableOne K (order b)
abbrev num (b : Bool) : coord K := MvPolynomial.X (order b 0)
abbrev xy : coord K := den K false * num K false

lemma xy_eq (b : Bool) : xy K = den K b * num K b := by
  cases b
  · rfl
  · simp [xy,den,num,variableOne,order,mul_comm]

lemma num_mem (b : Bool) : num K b ∈ grading K 1 := MvPolynomial.isHomogeneous_X K _

abbrev ratio (b : Bool) : chartRing K (order b) :=
  Away.isLocalizationElem (variableOne_mem K (order b)) (num_mem K b)

abbrev constantFrac (b : Bool) (c : K) : chartRing K (order b) :=
  Away.mk (grading K) (variableOne_mem K (order b)) 0 (MvPolynomial.C c)
    (by simp)

@[simp] lemma dehom_constant (b : Bool) (c : K) :
    dehom K (order b) (constantFrac K b c) = Polynomial.C c := by
  simp [constantFrac, specialize]

private theorem ringHom_ext (b : Bool) {S : Type*} [CommRing S]
    {f g : chartRing K (order b) →+* S}
    (hc : ∀ c, f (constantFrac K b c) = g (constantFrac K b c))
    (hx : f (ratio K b) = g (ratio K b)) : f = g := by
  let e := chartRingEquiv K (order b)
  have h : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change f (e.symm (Polynomial.C c)) = g (e.symm (Polynomial.C c))
      rw [show e.symm (Polynomial.C c) = constantFrac K b c from
        e.symm_apply_eq.mpr (dehom_constant K b c).symm]
      exact hc c
    · change f (e.symm Polynomial.X) = g (e.symm Polynomial.X)
      rw [show e.symm Polynomial.X = ratio K b from
        e.symm_apply_eq.mpr (dehom_ratio K (order b)).symm]
      exact hx
  apply RingHom.ext
  intro z
  simpa using RingHom.congr_fun h (e z)

abbrev overlapRing := Away (grading K) (xy K)

abbrev restriction (b : Bool) : chartRing K (order b) →+* overlapRing K :=
  awayMap (grading K) (num_mem K b) (xy_eq K b)

abbrev laurentEval : coord K →+* LaurentPolynomial K :=
  (MvPolynomial.aeval ![T 1, 1]).toRingHom

theorem laurentEval_X_zero : laurentEval K (MvPolynomial.X 0) = T 1 := by simp [laurentEval]

theorem laurentEval_X_one : laurentEval K (MvPolynomial.X 1) = 1 := by simp [laurentEval]

theorem laurentEval_xy : laurentEval K (xy K) = T 1 := by
  simp [laurentEval,xy,den,num,variableOne,order]

private theorem invertParam : (T 1 : LaurentPolynomial K) * T (-1) = 1 := by
  rw [← T_add]
  norm_num

def overlapDehom : overlapRing K →+* LaurentPolynomial K :=
  (Localization.awayLift (laurentEval K) (xy K)
    (isUnit_iff_exists_inv.mpr ⟨T (-1), by rw [laurentEval_xy]; exact invertParam K⟩)).comp
    (algebraMap (overlapRing K) (Localization.Away (xy K)))

theorem overlapDehom_mk {d : ℕ} (hd : xy K ∈ grading K d) (n : ℕ) (a : coord K)
    (ha : a ∈ grading K (n • d)) :
    overlapDehom K (Away.mk (grading K) hd n a ha) = laurentEval K a * T (-1)^n := by
  change Localization.awayLift (laurentEval K) (xy K)
    (isUnit_iff_exists_inv.mpr ⟨T (-1), by rw [laurentEval_xy]; exact invertParam K⟩)
    (Away.mk (grading K) hd n a ha).val = _
  rw [Away.val_mk, Localization.awayLift_mk (v:=T (-1)) (hv:=by rw [laurentEval_xy]; exact invertParam K)]

theorem restriction_mk (b : Bool) (n : ℕ) (a : coord K) (ha : a ∈ grading K (n • 1)) :
    overlapDehom K (restriction K b (Away.mk (grading K) (variableOne_mem K (order b)) n a ha)) =
    laurentEval K (a * (num K b)^n) * T (-1)^n := by
  unfold restriction
  rw [awayMap_mk]
  exact overlapDehom_mk K _ n _ _

abbrev parameter : Bool → (Polynomial K →ₐ[K] LaurentPolynomial K)
  | false => Polynomial.toLaurentAlg
  | true => (invert (R:=K)).toAlgHom.comp Polynomial.toLaurentAlg

/-- Evaluation on the Laurent chart agrees with both dehomogenizations after
the polynomial parameters are sent to T and T⁻¹ respectively. -/
theorem restriction_dehom (b : Bool) :
    (overlapDehom K).comp (restriction K b) = (parameter K b).toRingHom.comp (dehom K (order b)) := by
  apply ringHom_ext K b
  · intro c
    change overlapDehom K (restriction K b (constantFrac K b c)) =
      parameter K b (dehom K (order b) (constantFrac K b c))
    rw [dehom_constant]
    unfold constantFrac
    rw [restriction_mk]
    simp only [pow_zero,mul_one]
    change MvPolynomial.aeval ![T 1, 1] (MvPolynomial.C c) = (parameter K b) ((algebraMap K (Polynomial K)) c)
    rw [MvPolynomial.aeval_C, (parameter K b).commutes]
  · change overlapDehom K (restriction K b (ratio K b)) =
      parameter K b (dehom K (order b) (ratio K b))
    rw [dehom_ratio]
    unfold ratio Away.isLocalizationElem
    rw [restriction_mk]
    cases b
    · change laurentEval K ((MvPolynomial.X 0)^1 * (MvPolynomial.X 0)^1) * T (-1)^1 =
        Polynomial.toLaurent Polynomial.X
      simp only [pow_one,map_mul,laurentEval_X_zero,Polynomial.toLaurent_X,mul_assoc,invertParam,mul_one]
    · have hn : num K true = MvPolynomial.X 1 := by simp [num,order]
      change laurentEval K ((num K true)^1 * (num K true)^1) * T (-1)^1 =
        invert (Polynomial.toLaurent Polynomial.X)
      simp only [hn,pow_one,map_mul,laurentEval_X_one,one_mul,Polynomial.toLaurent_X,invert_T]

abbrev chartSpecIso (b : Bool) : QuinticLine.chart K ≅ Spec (CommRingCat.of (chartRing K (order b))) :=
  Scheme.Spec.mapIso (chartRingEquiv K (order b)).toCommRingCatIso.op

abbrev basicι (b : Bool) := Proj.awayι (grading K) (den K b)
  (variableOne_mem K (order b)) Nat.zero_lt_one

abbrev chartMap (b : Bool) : QuinticLine.chart K ⟶ Proj (grading K) :=
  (chartSpecIso K b).hom ≫ basicι K b

lemma chartMap_range (b : Bool) : (chartMap K b).opensRange = Proj.basicOpen (grading K) (den K b) :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

abbrev torusMap : QuinticLine.torus K ⟶ Spec (CommRingCat.of (overlapRing K)) :=
  Spec.map (CommRingCat.ofHom (overlapDehom K))

theorem chart_transition (b : Bool) : QuinticLine.transition K b ≫ (chartSpecIso K b).hom =
    torusMap K ≫ Spec.map (CommRingCat.ofHom (restriction K b)) := by
  cases b
  · change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (restriction_dehom K false).symm
  · change (Spec.map _ ≫ Spec.map _) ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (restriction_dehom K true).symm

abbrev productι : Spec (CommRingCat.of (overlapRing K)) ⟶ Proj (grading K) :=
  Proj.awayι (grading K) (xy K) (SetLike.mul_mem_graded (variableOne_mem K (order false))
    (num_mem K false)) (by decide : 0 < 1 + 1)

theorem chart_transition_proj (b : Bool) :
    QuinticLine.transition K b ≫ chartMap K b = torusMap K ≫ productι K := by
  change QuinticLine.transition K b ≫ (chartSpecIso K b).hom ≫ basicι K b = _
  rw [← Category.assoc, chart_transition, Category.assoc]
  exact congrArg (torusMap K ≫ ·)
    (Proj.SpecMap_awayMap_awayι (grading K) (variableOne_mem K (order b))
      Nat.zero_lt_one (num_mem K b) (xy_eq K b))

/-- The polynomial line glued along inversion maps to the actual Proj of the
binary polynomial ring. -/
def toProj : QuinticLine.model K ⟶ Proj (grading K) :=
  WidePushout.desc (torusMap K ≫ productι K) (chartMap K) (chart_transition_proj K)

@[reassoc (attr := simp)] theorem chartι_toProj (b : Bool) :
    QuinticLine.chartι K b ≫ toProj K = chartMap K b :=
  WidePushout.ι_desc (QuinticLine.transition K) _ _ (chart_transition_proj K) b

/-- The part of one polynomial chart lying in the other chart is its punctured line. -/
theorem chartMap_preimage_other (b : Bool) : chartMap K b ⁻¹ᵁ Proj.basicOpen (grading K) (num K b) =
    PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) := by
  unfold chartMap
  rw [Scheme.Hom.comp_preimage]
  rw [Proj.awayι_preimage_basicOpen _ (variableOne_mem K (order b)) Nat.zero_lt_one
    (num_mem K b) Nat.zero_lt_one]
  change PrimeSpectrum.basicOpen (dehom K (order b) (ratio K b)) = _
  rw [dehom_ratio]

theorem chart_square (b : Bool) : IsPullback (𝟙 (QuinticLine.chart K)) (QuinticLine.chartι K b)
    (chartMap K b) (toProj K) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (by simp)
  ext z
  change (∃ y : QuinticLine.chart K, chartMap K b y = toProj K z) ↔
    ∃ x : QuinticLine.chart K, QuinticLine.chartι K b x=z
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨c,x,rfl⟩ := QuinticLine.jointly_surjective K z
    by_cases eq : c=b
    · subst b; exact ⟨x,rfl⟩
    · have hden : den K b = num K c := by
        cases b <;> cases c <;> simp_all [den,num,variableOne,order]
      have hc := congrArg (fun f : QuinticLine.chart K ⟶ Proj (grading K) => f x)
        (chartι_toProj K c)
      have hp : chartMap K c x ∈ Proj.basicOpen (grading K) (num K c) := by
        rw [← hden, ← chartMap_range K b]
        exact ⟨y,hy.trans hc⟩
      change x ∈ chartMap K c ⁻¹ᵁ Proj.basicOpen (grading K) (num K c) at hp
      rw [chartMap_preimage_other] at hp
      have hx : x ∈ Set.range (QuinticLine.transition K c) :=
        (Set.ext_iff.mp (QuinticLine.line_torus_range K c) x).mpr hp
      obtain ⟨w,hw⟩ := hx
      refine ⟨QuinticLine.transition K b w,?_⟩
      rw [← hw]
      exact congrArg (fun f : QuinticLine.torus K ⟶ QuinticLine.model K => f w)
        ((WidePushout.arrow_ι (QuinticLine.transition K) b).trans
        (WidePushout.arrow_ι (QuinticLine.transition K) c).symm)
  · rintro ⟨x,rfl⟩
    exact ⟨x,(congrArg (fun f : QuinticLine.chart K ⟶ Proj (grading K) => f x)
      (chartι_toProj K b)).symm⟩

def comparisonCover : (Proj (grading K)).OpenCover where
  I₀ := Bool
  X := fun _ => QuinticLine.chart K
  f := chartMap K
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_,fun _ => inferInstance⟩
    have h := Proj.iSup_basicOpen_eq_top (grading K) MvPolynomial.X (irrelevant_le_span_variables K)
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (h.ge (show x ∈ ⊤ from trivial))
    obtain ⟨b,hb⟩ : ∃ b : Bool, den K b = MvPolynomial.X i := by
      by_cases hi : i=0
      · subst i; exact ⟨true, by simp [den,variableOne,order]⟩
      · have : i = 1 := by omega
        subst i; exact ⟨false,rfl⟩
    refine ⟨b,?_⟩
    have hy : x ∈ (chartMap K b).opensRange := by rwa [chartMap_range,hb]
    exact hy

set_option backward.isDefEq.respectTransparency.types false in
/-- The glued polynomial line is scheme-isomorphic to Proj K[X₀,X₁]. -/
theorem toProj_isIso : IsIso (toProj K) := by
  change MorphismProperty.isomorphisms _ (toProj K)
  apply IsZariskiLocalAtTarget.of_openCover (comparisonCover K)
  intro b
  change MorphismProperty.isomorphisms _ (pullback.snd (toProj K) (chartMap K b))
  have pb := (chart_square K b).flip
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=MorphismProperty.isomorphisms _) pb.isoPullback.hom,
    pb.isoPullback_hom_snd]
  exact inferInstanceAs (IsIso (𝟙 (QuinticLine.chart K)))

/-- The finite projection of the actual quintic to the homogeneous projective line. -/
abbrev quinticProjection := QuinticLine.fromQuintic K ≫ toProj K

theorem quinticProjection_isFinite : IsFinite (quinticProjection K) := by
  let := QuinticLine.fromQuintic_isFinite K
  let := toProj_isIso K
  infer_instance

end OddPerfect.QuinticProj
end
