module

public import OddPerfect.PerfectQuinticRings
public import Mathlib.AlgebraicGeometry.Gluing
import all OddPerfect.PerfectQuinticRings

/-!
# The quintic scheme from its two affine charts

BRANCH_MAP: ROOT. Discharge the geometric hypotheses needed to apply the
public Faltings theorem to V²=4U⁵−3.

We glue Spec A and Spec B by their verified Laurent-localization restrictions.
The glued scheme has a two-element affine open cover and a morphism to Spec K.
-/

@[expose] public section
noncomputable section
universe u
namespace OddPerfect.QuinticScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OddPerfect.QuinticRings
variable (K : Type u) [Field K]

abbrev affineChart := Spec (CommRingCat.of (A K))
abbrev infinityChart := Spec (CommRingCat.of (B K))
abbrev overlap := Spec (CommRingCat.of (W K))

/-- The two overlap maps are induced by the actual coordinate restrictions. -/
abbrev toAffine : overlap K ⟶ affineChart K := Spec.map (CommRingCat.ofHom (restrictA K).toRingHom)
abbrev toInfinity : overlap K ⟶ infinityChart K := Spec.map (CommRingCat.ofHom (restrictB K).toRingHom)

instance : IsOpenImmersion (toAffine K) := IsOpenImmersion.of_isLocalization
  (R:=A K) (S:=W K) (QuadraticAlgebra.C Polynomial.X : A K)

instance : IsOpenImmersion (toInfinity K) := IsOpenImmersion.of_isLocalization
  (R:=B K) (S:=W K) (QuadraticAlgebra.C Polynomial.X : B K)

/-- False selects the affine quintic and true selects the chart at infinity. -/
abbrev chart : Bool → Scheme.{u}
  | false => affineChart K
  | true => infinityChart K

abbrev transition : (b : Bool) → overlap K ⟶ chart K b
  | false => toAffine K
  | true => toInfinity K

/-- The common open overlap maps to the two affine schemes. -/
abbrev diagram := WidePushoutShape.wideSpan (overlap K) (chart K) (transition K)

instance diagram_isOpenImmersion {i j : WidePushoutShape Bool} (f : i ⟶ j) :
    IsOpenImmersion ((diagram K).map f) := by
  cases f with
  | id i => change IsOpenImmersion (𝟙 _); infer_instance
  | init b => cases b
              · exact inferInstanceAs (IsOpenImmersion (toAffine K))
              · exact inferInstanceAs (IsOpenImmersion (toInfinity K))

/-- The scheme formed by gluing the two affine charts along the Laurent overlap. -/
def model : Scheme.{u} := colimit (diagram K)

/-- The open embedding of each chart into the glued scheme. -/
abbrev chartι (b : Bool) : chart K b ⟶ model K := colimit.ι (diagram K) (some b)

instance chartι_isOpenImmersion (b : Bool) : IsOpenImmersion (chartι K b) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (diagram K) (some b)))

abbrev affineι : affineChart K ⟶ model K := chartι K false
abbrev infinityι : infinityChart K ⟶ model K := chartι K true

/-- The map from either restriction to the glued scheme is the same. -/
theorem overlap_compatibility : toAffine K ≫ affineι K = toInfinity K ≫ infinityι K :=
  (WidePushout.arrow_ι (transition K) false).trans (WidePushout.arrow_ι (transition K) true).symm

/-- The two affine chart maps jointly cover every point of the glued scheme. -/
theorem jointly_surjective (x : model K) : ∃ b : Bool, ∃ y : chart K b, chartι K b y=x := by
  obtain ⟨i,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (diagram K) x
  cases i with
  | none =>
    refine ⟨false,toAffine K y,?_⟩
    rw [← Scheme.Hom.comp_apply]
    exact (congrArg (fun f : overlap K ⟶ model K => f y)
      (WidePushout.arrow_ι (transition K) false)).trans hy
  | some b => exact ⟨b,y,hy⟩

/-- Points from the two different charts agree precisely when they come from
one point of their common Laurent spectrum. -/
theorem meet_iff (x : affineChart K) (y : infinityChart K) :
    affineι K x=infinityι K y ↔ ∃ w : overlap K, toAffine K w=x ∧ toInfinity K w=y := by
  constructor
  · intro eq
    obtain ⟨i,f,g,w,hx,hy⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram K)
      (i:=some false) (j:=some true)).mp eq
    cases f with
    | id => cases g
    | init => cases g; exact ⟨w,hx,hy⟩
  · rintro ⟨w,rfl,rfl⟩
    exact congrArg (fun f : overlap K ⟶ model K => f w) (overlap_compatibility K)

/-- The fiber product of the two actual open embeddings is the Laurent chart,
with its two original restriction morphisms as its projections. -/
theorem overlap_isPullback : IsPullback (toAffine K) (toInfinity K) (affineι K) (infinityι K) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (overlap_compatibility K).symm
  ext y
  change (∃ x : affineChart K, affineι K x=infinityι K y) ↔
    ∃ w : overlap K, toInfinity K w=y
  constructor
  · rintro ⟨x,eq⟩
    obtain ⟨w,_,yw⟩ := (meet_iff K x y).mp eq
    exact ⟨w,yw⟩
  · rintro ⟨w,rfl⟩
    exact ⟨toAffine K w,(meet_iff K _ _).mpr ⟨w,rfl,rfl⟩⟩

/-- The actual two-chart open cover. -/
def openCover : (model K).OpenCover where
  I₀ := Bool
  X := chart K
  f := chartι K
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨jointly_surjective K,fun b => chartι_isOpenImmersion K b⟩

/-- Each affine chart has its canonical structure map to Spec K. -/
abbrev chartToBase : (b : Bool) → chart K b ⟶ Spec (CommRingCat.of K)
  | false => Spec.algebraMap K (A K)
  | true => Spec.algebraMap K (B K)

theorem transition_over (b : Bool) : transition K b ≫ chartToBase K b = Spec.algebraMap K (W K) := by
  cases b
  · change toAffine K ≫ Spec.algebraMap K (A K) = _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext ((restrictA K).comp_algebraMap)
  · change toInfinity K ≫ Spec.algebraMap K (B K) = _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext ((restrictB K).comp_algebraMap)

/-- The two affine K-scheme structures descend along the overlap. -/
def toBase : model K ⟶ Spec (CommRingCat.of K) :=
  WidePushout.desc (Spec.algebraMap K (W K)) (chartToBase K) (transition_over K)

@[reassoc (attr := simp)] theorem chartι_toBase (b : Bool) :
    chartι K b ≫ toBase K = chartToBase K b :=
  WidePushout.ι_desc (transition K) (Spec.algebraMap K (W K)) (chartToBase K) (transition_over K) b

@[reassoc (attr := simp)] theorem affineι_toBase :
    affineι K ≫ toBase K = Spec.algebraMap K (A K) := chartι_toBase K false

@[reassoc (attr := simp)] theorem infinityι_toBase :
    infinityι K ≫ toBase K = Spec.algebraMap K (B K) := chartι_toBase K true

end OddPerfect.QuinticScheme
end
