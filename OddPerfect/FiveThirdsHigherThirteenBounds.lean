module

public import OddPerfect.FiveThirdsSparseBounds
import all OddPerfect.FiveThirdsFiniteGeometric
import all OddPerfect.FiveThirdsSquareGridBound
import all OddPerfect.PomeranceAbundancy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Large suppliers when the exponent at 13 is greater than two

BRANCH_MAP: ROOT. Closure argument: rule out every odd perfect number with exact
5 and 3² and fewer than three distinct prime fourth powers, without a condition
on the exponent at 13.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

private def smallPure : Finset (Fin 2 → ℕ) :=
  ([![0,0], ![1,0], ![2,0], ![3,0], ![4,0]] : List (Fin 2 → ℕ)).toFinset

private def higherWeight := monomialWeight (fun i : Fin 2 => 1/((![3,50] i:ℕ):ℚ))

private theorem pure_impossible {x p : ℕ} (large : 7≤x) {a : Fin 2 → ℕ} (ha : a∈smallPure)
    (eqn : x^2+x+1 = 13^(a 0)*p^(a 1)) : False := by
  have mem : x^2+x+1∈([1,13,169,2197,28561] : List ℕ) := by
    rw [eqn]
    simp [smallPure] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp
  have ub : x^2+x+1 ≤28561 := by
    simp at mem
    omega
  have bound : x≤170 := by nlinarith
  exact (by decide +kernel : ∀ i ∈ Icc 7 170, i^2+i+1∉([1,13,169,2197,28561] : List ℕ))
    x (mem_Icc.mpr ⟨large,bound⟩) mem

private theorem higher_regular_reciprocals {p : ℕ} (hp : 2500≤p) (s : Finset ℕ)
    (hx : ∀ x∈s, 7≤x) (hr : ∀ x∈s, ∃ a b : ℕ, x^2+x+1=13^a*p^b) :
    (∑ x∈s, (x:ℚ)⁻¹)≤75/49-121/81 := by
  classical
  have selection (x : ℕ) : ∃ a : Fin 2 → ℕ, x∈s → x^2+x+1=13^(a 0)*p^(a 1) := by
    by_cases m : x∈s
    · obtain ⟨a,b,eqn⟩ := hr x m
      exact ⟨![a,b],fun _ => eqn⟩
    · exact ⟨0,fun h => (m h).elim⟩
  choose f hf using selection
  have inj : Set.InjOn f s := by
    intro x hxs y hys eqn
    apply quadratic_injective
    rw [hf x hxs,hf y hys,eqn]
  have scale (x) (hm : x∈s) : (x:ℚ)⁻¹≤higherWeight (f x) := by
    refine inv_le_monomial ![3,50] ![13,p] (f x) (by have := hx x hm; omega) ?_ ?_ ?_
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val_succ]; omega
    · simpa [Fin.prod_univ_succ] using hf x hm
  have dis : Disjoint (s.image f) smallPure := by
    rw [disjoint_left]
    intro v hv hc
    obtain ⟨x,mem,rfl⟩ := mem_image.mp hv
    exact pure_impossible (hx x mem) hc (hf x mem)
  have mass := monomialWeight_sum (fun i : Fin 2 => 1/((![3,50] i:ℕ):ℚ))
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num) (s.image f ∪ smallPure)
  change ∑ v∈(s.image f ∪ smallPure), higherWeight v ≤ _ at mass
  rw [sum_union dis] at mass
  have pure : (∑ v∈smallPure,higherWeight v)=(121/81:ℚ) := by decide +kernel
  have full : (∏ i : Fin 2, (1:ℚ) / (1-1/((![3,50] i:ℕ):ℚ)))=75/49 := by decide +kernel
  rw [pure,full] at mass
  have sum := sum_le_sum scale
  rw [←sum_image inj] at sum
  linarith

/-- If neither small-prime alternative occurs, the whole residual product is deficient. -/
theorem higher_thirteen_index_gap {p r : ℕ} (hp : 2500≤p) (hr : 200≤r) (s exc : Finset ℕ)
    (he : exc.card≤2) (hx : ∀ x∈s, 7≤x) (large : ∀ x∈s, x∈exc → 200≤x)
    (regular : ∀ x∈s, x∉exc → ∃ a b : ℕ, x^2+x+1=13^a*p^b) :
    primeAbundancyLimit p * primeAbundancyLimit r * (∏ x∈s, primeAbundancyLimit x) < (180/169:ℚ) := by
  let irr := s.filter fun x => x∈exc
  let reg := s.filter fun x => x∉exc
  have hc : irr.card≤2 := (card_le_card (show irr⊆exc from fun x hm => (mem_filter.mp hm).2)).trans he
  have small : (∑ x∈irr, (x:ℚ)⁻¹)≤2/200 := calc
    _ ≤ ∑ _x∈irr, (1/200:ℚ) := sum_le_sum (fun x hm => by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast large x (mem_filter.mp hm).1 (mem_filter.mp hm).2))
    _ = (irr.card:ℚ)*(1/200:ℚ) := by simp
    _ ≤ _ := by
      have bound : (irr.card:ℚ)≤2 := by exact_mod_cast hc
      linarith
  have bound := higher_regular_reciprocals hp reg (fun x hm => hx x (mem_filter.mp hm).1)
    (fun x hm => regular x (mem_filter.mp hm).1 (mem_filter.mp hm).2)
  have split : (∑ x∈irr, (x:ℚ)⁻¹)+(∑ x∈reg, (x:ℚ)⁻¹)=∑ x∈s, (x:ℚ)⁻¹ :=
    sum_filter_add_sum_filter_not _ _ _
  have inv := product_one_sub_errors s (fun x => (x:ℚ)⁻¹) (fun x hm =>
    inverse_mem_unit (by have := hx x hm; omega))
  let d : ℚ := 1-2/200-(75/49-121/81)
  have pos : 0<d := by decide +kernel
  have low : d ≤∏ x∈s, (1-(x:ℚ)⁻¹) := by dsimp [d]; linarith
  have cancel : (∏ x∈s, primeAbundancyLimit x)*(∏ x∈s, (1-(x:ℚ)⁻¹))=1 := by
    rw [←prod_mul_distrib]
    exact prod_eq_one fun x hm => limit_mul_inverse (by have := hx x hm; omega)
  have nonneg (q : ℕ) : 0≤primeAbundancyLimit q := div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg (q-1))
  have prodBound : (∏ x∈s, primeAbundancyLimit x)≤1/d := by
    apply (le_div_iff₀ pos).mpr
    exact (mul_le_mul_of_nonneg_left low (prod_nonneg fun x _ => nonneg x)).trans_eq cancel
  have hpr := mul_le_mul (primeAbundancyLimit_antitone (by decide : 1<2500) hp)
    (primeAbundancyLimit_antitone (by decide : 1<200) hr) (nonneg r) (nonneg 2500)
  exact (mul_le_mul hpr prodBound (prod_nonneg fun x _ => nonneg x) (mul_nonneg (nonneg 2500) (nonneg 200))).trans_lt
    (by decide +kernel : primeAbundancyLimit 2500 * primeAbundancyLimit 200 * (1/d) < (180/169:ℚ))

end OddPerfect.FiveThirds
