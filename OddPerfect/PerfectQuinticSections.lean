module

public import OddPerfect.PerfectQuinticScheme
public import OddPerfect.PerfectQuinticSchemePoints
public import OddPerfect.PerfectLengthFiniteness

/-!
# Finiteness via the rational sections of the glued quintic

BRANCH_MAP: ROOT. Closure argument: Reduce the bounded-exception family to
finiteness of rational sections on the concrete two-chart scheme used for
the application of Faltings.
-/

public section
namespace OddPerfect.QuinticScheme
open AlgebraicGeometry CategoryTheory

/-- The K-rational sections of the concrete scheme over its ground field. -/
def rationalSections (K : Type*) [Field K] : Set (Spec (CommRingCat.of K) ⟶ model K) :=
  {σ | σ ≫ toBase K = 𝟙 _}

/-- Affine solutions embed into the sections of the actual two-chart scheme. -/
noncomputable def affineToSection (K : Type*) [Field K] :
    quinticAffinePoints K ↪ rationalSections K :=
  QuinticPoints.projectivePointEmbedding K (toBase K) (affineι K) (affineι_toBase K)

/-- A separate finiteness assertion about sections over each radical field
suffices. No scheme-theoretic hypotheses about smoothness or genus are assumed
as local project axioms. -/
theorem finite_bounded_length_of_quintic_sections (h k : ℕ)
    (sections : ∀ T : Finset ℕ, (rationalSections (quinticRootField T)).Finite) :
    Set.Finite {N : ℕ | Odd N ∧ N.Perfect ∧
      (N.primeFactors \ FiveThirds.lengthThreeComponents N).card ≤ h ∧
      (FiveThirds.splitLengthBases N).card ≤ k} := by
  apply FiveThirds.finite_bounded_length_of_fixed_quintic h k
  intro T
  let K := quinticRootField T
  let : Finite (rationalSections K) := sections T
  exact Finite.of_injective (affineToSection K) (affineToSection K).injective

end OddPerfect.QuinticScheme
