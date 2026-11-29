module

public import OddPerfect.FiveThirdsBrunIntersections
public import OddPerfect.FiveThirdsBrunResidues
public import OddPerfect.FiveThirdsBrunRounding
public import OddPerfect.FiveThirdsBrunTruncation
public import OddPerfect.FiveThirdsBrunProduct
public import Mathlib.NumberTheory.PrimeCounting
import all OddPerfect.FiveThirdsBrunIntersections
import all OddPerfect.FiveThirdsSieveAvoidance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite upper bound for the ordinary-base sieve

BRANCH_MAP: ROOT. Bound the eligible ordinary prime count by a convergent
reciprocal sieve, so every exact-five two-high candidate intersects a fixed
finite set of ordinary bases.

The count bound below is finite for each choice of its parameters. It combines
even Bonferroni truncation, the CRT intersection counts, and the total rounding
error over the distinct squarefree moduli.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

/-- Inputs below X surviving every local residue test in a finite sieve. -/
def brunSurvivors (I : Finset ℕ) (S : (r : ℕ) → Finset (ZMod r)) (X : ℕ) : Finset ℕ :=
  (range X).filter fun n => ∀ r ∈ I, (n : ZMod r) ∉ S r

/-- Relative density of the local residue set. -/
noncomputable def brunLocalDensity (S : (r : ℕ) → Finset (ZMod r)) (r : ℕ) : ℝ :=
  (S r).card / (r : ℝ)

/-- Finite upper-bound sieve with arbitrary residue sets and prime moduli at
most z. The truncation order k is even and may be zero. -/
theorem brun_survivors_bound (I : Finset ℕ) (S : (r : ℕ) → Finset (ZMod r)) (X : ℕ)
    {z k : ℕ} (hp : ∀ r ∈ I, r.Prime) (hz : 1 ≤ z) (hmax : ∀ r ∈ I, r ≤ z)
    (even : Even k) :
    let g := brunLocalDensity S
    ((brunSurvivors I S X).card : ℝ) ≤
      (X : ℝ) * ((∏ r ∈ I, (1-g r)) + (∏ r ∈ I, (1+2*g r))/(2:ℝ)^(k+1)) +
        ((z:ℝ)^k)^2 := by
  classical
  let g := brunLocalDensity S
  let ν := fun D : Finset ℕ => ∏ r ∈ D, (S r).card
  let w := fun D : Finset ℕ => ∏ r ∈ D, g r
  let C := fun D : Finset ℕ => (brunIntersection D S X).card
  let T := I.powerset.filter (fun D => D.card≤k)
  let sign := fun D : Finset ℕ => (-1 : ℝ)^D.card
  have bon : ((brunSurvivors I S X).card : ℝ) ≤ ∑ D ∈ T, sign D * (C D : ℝ) := by
    change (((range X).filter fun x => ∀ r∈I, ¬ (x : ZMod r)∈S r).card : ℝ) ≤
      ∑ D ∈ I.powerset with D.card≤k, (-1:ℝ)^D.card *
        (((range X).filter fun x => ∀ r∈D, (x : ZMod r)∈S r).card:ℝ)
    exact_mod_cast finite_bonferroni_upper (range X) I (fun x r => (x : ZMod r)∈S r) even
  have point (D : Finset ℕ) (hD : D∈T) :
      sign D * (C D : ℝ) ≤ (X:ℝ)*(sign D * w D) + (ν D : ℝ) := by
    have hprime : ∀ r ∈ D, r.Prime := fun r hr => hp r (mem_powerset.mp (mem_filter.mp hD).1 hr)
    have err : |(C D : ℝ) - (X:ℝ)*w D| ≤ (ν D : ℝ) := by
      simpa [C, w, g, brunLocalDensity, ν, prod_div_distrib, Nat.cast_prod, mul_div_assoc] using
        brun_intersection_card_error D S hprime X
    have signederr : sign D * ((C D:ℝ)-(X:ℝ)*w D) ≤ (ν D:ℝ) := by
      apply (le_abs_self _).trans
      simpa [sign, abs_mul, abs_pow] using err
    linarith only [signederr]
  have rounded : (∑ D ∈ T, (ν D : ℝ)) ≤ ((z:ℝ)^k)^2 := by
    exact_mod_cast brun_rounding_mass I S (k:=k) hp hz hmax
  have euler := finite_euler_product_truncation I g
    (fun r _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) k
  have trunc : (∑ D ∈ T, sign D*w D) ≤
      (∏ r ∈ I, (1-g r)) + (∏ r ∈ I, (1+2*g r))/(2:ℝ)^(k+1) := by
    have := (abs_le.mp euler).1
    change _ ≤ (∏ r ∈ I, (1-g r)) - (∑ D ∈ T, sign D*w D) at this
    linarith only [this]
  calc ((brunSurvivors I S X).card : ℝ) ≤ _ := bon
       _ ≤ ∑ D ∈ T, ((X:ℝ)*(sign D*w D)+(ν D:ℝ)) := sum_le_sum point
       _ = (X:ℝ)*(∑ D ∈ T, sign D*w D) + ∑ D ∈ T, (ν D:ℝ) := by
         rw [sum_add_distrib, mul_sum]
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left trunc (Nat.cast_nonneg X)) rounded

/-- Prime inputs below X satisfying every arithmetic avoidance condition. -/
noncomputable def brunAdmissibleBelow (X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter squareSieveAdmissible

/-- Explicit finite estimate for all possible ordinary square bases below X.
Only primes at most z are charged to the extra endpoint term. -/
theorem brun_admissible_bound (X : ℕ) {z k : ℕ} (hz : 1≤z) (even : Even k) :
    let I := Nat.primesLE z
    let g := brunLocalDensity brunBadResidues
    ((brunAdmissibleBelow X).card : ℝ) ≤ (z : ℝ) +
      (X : ℝ)*((∏ r ∈ I, (1-g r))+(∏ r ∈ I,(1+2*g r))/(2:ℝ)^(k+1)) +
        ((z:ℝ)^k)^2 := by
  classical
  let I := Nat.primesLE z
  let U := brunSurvivors I brunBadResidues X
  have sub : brunAdmissibleBelow X ⊆ Icc 1 z ∪ U := by
    intro x hx
    obtain ⟨xlt, admissible⟩ := mem_filter.mp hx
    by_cases small : x≤z
    · exact mem_union_left _ (mem_Icc.mpr ⟨admissible.1.one_le,small⟩)
    · apply mem_union_right _
      exact mem_filter.mpr ⟨xlt, fun r hr => brun_avoids_bad_residues admissible
        (lt_of_not_ge small) (Nat.prime_of_mem_primesLE hr) (Nat.le_of_mem_primesLE hr)⟩
  have endpoint : (brunAdmissibleBelow X).card ≤ z + U.card := by
    simpa [Nat.card_Icc] using (card_le_card sub).trans (card_union_le _ _)
  have endpoint' : ((brunAdmissibleBelow X).card:ℝ) ≤ (z:ℝ)+(U.card:ℝ) := by
    exact_mod_cast endpoint
  have cut := brun_survivors_bound I brunBadResidues X (fun _ => Nat.prime_of_mem_primesLE)
    hz (fun _ => Nat.le_of_mem_primesLE) even
  exact (endpoint'.trans (add_le_add_right cut _)).trans_eq (add_assoc _ _ _).symm

end OddPerfect.FiveThirds
