module

public import OddPerfect.PerfectBrunComponents
public import OddPerfect.PerfectBrunUniformTail
public import OddPerfect.PomeranceAbundancy
import all OddPerfect.PomeranceAbundancy
import all OddPerfect.FiveThirdsThreeHighClosure
import Mathlib.Data.Rat.BigOperators

/-!
# Uniform tails of divisor-sum components in perfect numbers

BRANCH_MAP: ROOT. Bound the large-prime reciprocal contribution uniformly over
all odd perfect numbers to exclude escape of the ordinary support beyond every
finite bound.
-/

public section
namespace OddPerfect.FiveThirds
open Finset Filter

/-- The same cutoff controls the sum for every perfect number, including
components of unbounded exponent and with no bound on the number of exceptions. -/
theorem perfect_length_three_reciprocal_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ N : ℕ, N.Perfect →
      (∑ x ∈ (lengthThreeComponents N).filter (B < ·), (x:ℝ)⁻¹) < ε := by
  let T := fun a : {N : ℕ // N.Perfect} => lengthThreeComponents a.val
  obtain ⟨D,hD,cnt⟩ := perfect_brun_dyadic_component_count
  have count := brun_uniform_reciprocal_tail T ⟨D,hD,by
    filter_upwards [cnt] with m hm
    exact fun n hn _ a => hm n hn a.val a.property⟩
  obtain ⟨B,hB⟩ := count ε hε
  exact ⟨B,fun N hN => hB ⟨N,hN⟩⟩

/-- The combined abundancy of all such large components can be made
arbitrarily close to one using a cutoff independent of the perfect number. -/
theorem perfect_length_three_abundancy_tail (ε : ℚ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ N : ℕ, N.Perfect →
      (∏ x ∈ (lengthThreeComponents N).filter (B < ·),
        componentAbundancy x (N.factorization x)) < 1+ε := by
  let η := ε/(1+ε)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨B,tail⟩ := perfect_length_three_reciprocal_tail (η : ℝ) (by exact_mod_cast hη)
  refine ⟨B,fun N hN => ?_⟩
  let Z := (lengthThreeComponents N).filter (B < ·)
  have pr {x : ℕ} (hx : x∈Z) : 1<x :=
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hx).1).1).one_lt
  have casted : ((∑ x ∈ Z, (x:ℚ)⁻¹ : ℚ):ℝ) < (η:ℝ) := by
    push_cast
    exact tail N hN
  have sm := Rat.cast_lt.mp casted
  have loss := product_one_sub_errors Z (fun x => (x:ℚ)⁻¹) (fun x hx => inverse_mem_unit (pr hx))
  have positive : 0 < ∏ x ∈ Z, primeAbundancyLimit x := prod_pos fun x hx =>
    div_pos (by exact_mod_cast (pr hx).le.trans_lt' Nat.zero_lt_one)
      (by exact_mod_cast (Nat.sub_pos_of_lt (pr hx)))
  have cancel : (∏ x ∈ Z, primeAbundancyLimit x)*(∏ x ∈ Z, (1-(x:ℚ)⁻¹))=1 := by
    rw [←prod_mul_distrib]
    exact prod_eq_one fun x hx => limit_mul_inverse (pr hx)
  have lower : 1/(1+ε) < ∏ x ∈ Z, (1-(x:ℚ)⁻¹) := by
    calc _ = 1-η := by dsimp [η]; field_simp [show 1+ε≠0 by positivity]; ring
         _ < _ := (sub_lt_sub_left sm 1).trans_le loss
  have upper := mul_lt_mul_of_pos_left lower positive
  rw [cancel, ←mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), one_mul] at upper
  exact (prod_le_prod₀ (fun x _ => zero_le_one.trans (one_le_componentAbundancy x _))
    (fun x hx => comp_le_lim (pr hx))).trans_lt upper

end OddPerfect.FiveThirds
