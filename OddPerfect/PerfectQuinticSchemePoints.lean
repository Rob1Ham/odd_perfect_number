module

public import OddPerfect.PerfectQuinticRings
public import OddPerfect.PerfectQuinticRoots
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.OpenImmersion
import all OddPerfect.PerfectQuinticRoots
import all OddPerfect.PerfectQuinticRings
import Mathlib.Tactic.Ring

/-!
# From quintic coordinate pairs to rational sections

BRANCH_MAP: ROOT. Closure argument: Discharge the geometric hypotheses
needed to apply the public Faltings theorem to V²=4U⁵−3.

An affine solution evaluates the coordinate algebra over the ground
field. Contravariance of Spec gives an actual rational section. Composing
with an open immersion over the field preserves injectivity.
-/

public section
namespace OddPerfect.QuinticPoints
open OddPerfect.QuinticRings
open AlgebraicGeometry CategoryTheory Polynomial
universe u
variable (K : Type u) [Field K]

/-- Evaluation of a quintic coordinate-algebra element at an affine solution. -/
noncomputable def evaluate (P : quinticAffinePoints K) : A K →ₐ[K] K where
  toFun z := Polynomial.aeval P.val.1 z.re + P.val.2 * Polynomial.aeval P.val.1 z.im
  map_zero' := by simp
  map_one' := by
    change Polynomial.aeval P.val.1 (1 : Polynomial K) + P.val.2 * Polynomial.aeval P.val.1 0 = 1
    simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    have curve := P.property
    change P.val.2^2 = 4*P.val.1^5-3 at curve
    simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, ← curve]
    ring
  commutes' c := by
    change Polynomial.aeval P.val.1 (Polynomial.C c) + P.val.2 * Polynomial.aeval P.val.1 0 = _
    simp

@[simp] theorem evaluate_coordinates (P : quinticAffinePoints K) :
    evaluate K P (⟨Polynomial.X,0⟩ : A K) = P.val.1 ∧
      evaluate K P (⟨0,1⟩ : A K) = P.val.2 := by
  change Polynomial.aeval P.val.1 Polynomial.X + P.val.2 * Polynomial.aeval P.val.1 0 = _ ∧
    Polynomial.aeval P.val.1 0 + P.val.2 * Polynomial.aeval P.val.1 1 = _
  simp

theorem evaluate_injective : Function.Injective (evaluate K) := by
  intro P Q h
  apply Subtype.ext
  apply Prod.ext
  · exact (evaluate_coordinates K P).1.symm.trans
      ((congrArg (fun φ : A K →ₐ[K] K => φ ⟨Polynomial.X,0⟩) h).trans (evaluate_coordinates K Q).1)
  · exact (evaluate_coordinates K P).2.symm.trans
      ((congrArg (fun φ : A K →ₐ[K] K => φ ⟨0,1⟩) h).trans (evaluate_coordinates K Q).2)

/-- The corresponding morphism from the spectrum of the ground field. -/
noncomputable def affinePoint (P : quinticAffinePoints K) : Spec (.of K) ⟶ Spec (.of (A K)) :=
  Spec.map (CommRingCat.ofHom (evaluate K P).toRingHom)

theorem affinePoint_section (P : quinticAffinePoints K) :
    affinePoint K P ≫ Spec.algebraMap K (A K) = 𝟙 (Spec (.of K)) := by
  have comp : (evaluate K P).toRingHom.comp (algebraMap K (A K)) = RingHom.id K :=
    RingHom.ext (fun c => (evaluate K P).commutes c)
  rw [affinePoint, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, comp,
    CommRingCat.ofHom_id, Spec.map_id]

theorem affinePoint_injective : Function.Injective (affinePoint K) := by
  intro P Q h
  apply evaluate_injective K
  apply AlgHom.toRingHom_injective
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

/-- Distinct affine solutions give distinct sections on any scheme admitting
the quintic affine chart as an open subscheme over the ground field. -/
noncomputable def projectivePointEmbedding {X : Scheme.{u}} (π : X ⟶ Spec (.of K))
    (j : Spec (.of (A K)) ⟶ X) [IsOpenImmersion j]
    (over : j ≫ π = Spec.algebraMap K (A K)) :
    quinticAffinePoints K ↪ {σ : Spec (.of K) ⟶ X // σ ≫ π = 𝟙 _} where
  toFun P := ⟨affinePoint K P ≫ j, by rw [Category.assoc, over, affinePoint_section]⟩
  inj' P Q eq := affinePoint_injective K ((cancel_mono j).mp (congrArg Subtype.val eq))

/-- The finiteness conclusion of Faltings in its section formulation implies
finiteness of the affine coordinate solutions. -/
theorem finite_affinePoints_of_finite_sections {X : Scheme.{u}} (π : X ⟶ Spec (.of K))
    (j : Spec (.of (A K)) ⟶ X) [IsOpenImmersion j]
    (over : j ≫ π = Spec.algebraMap K (A K))
    (finiteSections : {σ : Spec (.of K) ⟶ X | σ ≫ π = 𝟙 _}.Finite) :
    (quinticAffinePoints K).Finite := by
  let e := projectivePointEmbedding K π j over
  let : Finite {σ : Spec (.of K) ⟶ X // σ ≫ π = 𝟙 _} := finiteSections
  exact Finite.of_injective e e.injective

end OddPerfect.QuinticPoints
