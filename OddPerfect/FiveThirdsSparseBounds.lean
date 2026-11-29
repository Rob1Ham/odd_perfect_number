module

public import OddPerfect.FiveThirdsFiniteGeometric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import all OddPerfect.FiveThirdsFiniteGeometric
import all OddPerfect.FiveThirdsSquareGridBound
import all OddPerfect.PomeranceAbundancy
import Mathlib.Tactic.FinCases

/-!
# Bounds for the contribution of square components with one higher target

BRANCH_MAP: ROOT. Rule out at most two additional high exponents in the
exact 5, 3², 13² case, for every exponent at 61.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

private def singleCenter : Finset (Fin 1 → ℕ) :=
  ([![0], ![1], ![2], ![3], ![4]] : List (Fin 1 → ℕ)).toFinset

theorem sparse_single_product (s exc : Finset ℕ) (he : exc.card≤1)
    (hx : ∀ x∈s, 10000<x) (hr : ∀ x∈s, x∉exc → ∃ a : ℕ, x^2+x+1=61^a) :
    (∏ x∈s, primeAbundancyLimit x)≤(10000/9993:ℚ) := by
  refine quadratic_product_bound ![7] ![61] singleCenter s exc _ (by norm_num) he
    (by intro i; fin_cases i; decide) ?_ hx ?_ ?_
  · intro i
    fin_cases i; norm_num [Matrix.cons_val_succ]
  · intro x hxs hi
    obtain ⟨a,v⟩ := hr x hxs hi
    exact ⟨![a],by simpa [Fin.prod_univ_succ,mul_assoc] using v⟩
  · decide +kernel

private def pairCenter : Finset (Fin 2 → ℕ) :=
  ([![0,0], ![0,1], ![0,2], ![0,3], ![0,4],
    ![1,0], ![1,1], ![1,2], ![1,3], ![2,0],
    ![2,1], ![2,2], ![2,3], ![3,0], ![3,1],
    ![3,2], ![4,0], ![4,1], ![5,0]] : List (Fin 2 → ℕ)).toFinset

theorem sparse_pair_product (s exc : Finset ℕ) {h : ℕ} (hh : 29≤h) (he : exc.card≤1)
    (hx : ∀ x∈s, 10000<x) (hr : ∀ x∈s, x∉exc → ∃ a b : ℕ, x^2+x+1=h^a*61^b) :
    (∏ x∈s, primeAbundancyLimit x)≤(1250/1247:ℚ) := by
  refine quadratic_product_bound ![5,7] ![h,61] pairCenter s exc _ (by norm_num) he
    (by intro i; fin_cases i <;> decide) ?_ hx ?_ ?_
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_succ]; omega
  · intro x hxs hi
    obtain ⟨a,b,v⟩ := hr x hxs hi
    exact ⟨![a,b],by simpa [Fin.prod_univ_succ,mul_assoc] using v⟩
  · decide +kernel

private def largePairCenter : Finset (Fin 2 → ℕ) :=
  ([![0,0], ![0,1], ![0,2], ![0,3], ![0,4],
    ![1,0], ![1,1]] : List (Fin 2 → ℕ)).toFinset

theorem sparse_largePair_product (s exc : Finset ℕ) {h : ℕ} (hh : 78400≤h) (he : exc.card≤1)
    (hx : ∀ x∈s, 10000<x) (hr : ∀ x∈s, x∉exc → ∃ a b : ℕ, x^2+x+1=h^a*61^b) :
    (∏ x∈s, primeAbundancyLimit x)≤(1000/999:ℚ) := by
  refine quadratic_product_bound ![280,7] ![h,61] largePairCenter s exc _ (by norm_num) he
    (by intro i; fin_cases i <;> decide) ?_ hx ?_ ?_
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_succ]; omega
  · intro x hxs hi
    obtain ⟨a,b,v⟩ := hr x hxs hi
    exact ⟨![a,b],by simpa [Fin.prod_univ_succ,mul_assoc] using v⟩
  · decide +kernel


private def dropWeight : (Fin 3 → ℕ) → ℚ := monomialWeight (fun i => 1/((![5,7,280] i:ℕ):ℚ))

private theorem removed_sum {h s : ℕ} (hh : 29≤h) (hs : 78400≤s) (t : Finset ℕ)
    (hx : ∀ x∈t, 280≤x)
    (hr : ∀ x∈t, ∃ a b c : ℕ, x^2+x+1=h^a*61^b*s^(c+1)) :
    ∑ x∈t, (x:ℚ)⁻¹ ≤ (5/4)*(7/6)/279 := by
  classical
  have choice (x : ℕ) : ∃ a : Fin 3 → ℕ, x∈t → x^2+x+1=h^(a 0)*61^(a 1)*s^(a 2+1) := by
    by_cases hxt : x∈t
    · obtain ⟨a,b,c,eq⟩ := hr x hxt
      exact ⟨![a,b,c], fun _ => eq⟩
    · exact ⟨fun _ => 0,fun mem => (hxt mem).elim⟩
  choose f hf using choice
  have inj : Set.InjOn f t := by
    intro x hxt y hyt eq
    apply quadratic_injective
    rw [hf x hxt,hf y hyt,eq]
  have scale (x) (hm : x∈t) : (x:ℚ)⁻¹≤(1/280)*dropWeight (f x) := by
    let v := f x
    have prev := inv_le_monomial ![5,7,280] ![h,61,s] ![v 0,v 1,v 2+1]
      (show 0<x by have := hx x hm; omega)
      (by intro i; fin_cases i <;> decide)
      (by intro i; fin_cases i <;> norm_num [Matrix.cons_val_succ] <;> omega)
      (by simpa [v,Fin.prod_univ_succ,mul_assoc] using hf x hm)
    refine prev.trans_eq ?_
    have id (a : Fin 3 → ℕ) :
        monomialWeight (fun i => 1/((![5,7,280] i:ℕ):ℚ)) ![a 0,a 1,a 2+1] =
        (1/280)*dropWeight a := by
      simp [dropWeight,monomialWeight,Fin.prod_univ_succ,pow_succ]
      ring
    exact id v
  have max := monomialWeight_sum (fun i : Fin 3 => 1/((![5,7,280] i:ℕ):ℚ))
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num) (t.image f)
  calc
    _ ≤ ∑ x∈t, (1/280:ℚ)*dropWeight (f x) := sum_le_sum scale
    _ = (1/280:ℚ)*∑ a∈t.image f, dropWeight a := by rw [←mul_sum,sum_image inj]
    _ ≤ (1/280:ℚ)*∏ i : Fin 3, 1/(1-1/((![5,7,280] i:ℕ):ℚ)) :=
      mul_le_mul_of_nonneg_left max (by norm_num)
    _ = _ := by norm_num [Fin.prod_univ_succ]


/-- All components sending to a high prime at least 78400 have small total
abundancy. The exceptional set may contain one square sending to 13. -/
theorem sparse_removed_product {h p : ℕ} (hh : 29≤h) (hp : 78400≤p) (s exc : Finset ℕ)
    (he : exc.card≤1) (large : ∀ x∈s, 280≤x)
    (hr : ∀ x∈s, x∉exc → ∃ a b c : ℕ, x^2+x+1=h^a*61^b*p^(c+1)) :
    (∏ x∈s, primeAbundancyLimit x)≤1/(1-1/280-(5/4)*(7/6)/279:ℚ) := by
  let irr := s.filter fun x => x∈exc
  let reg := s.filter fun x => x∉exc
  have hc : irr.card≤1 := (card_le_card (show irr⊆exc from fun x hm => (mem_filter.mp hm).2)).trans he
  have small : (∑ x∈irr, (x:ℚ)⁻¹)≤1/280 := calc
    _ ≤ ∑ _x∈irr, (1/280:ℚ) := sum_le_sum (fun x hm => by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast large x (mem_filter.mp hm).1))
    _ = (irr.card:ℚ)*(1/280:ℚ) := by simp
    _ ≤ _ := by
      have hcast : (irr.card:ℚ)≤1 := by exact_mod_cast hc
      linarith
  have tail := removed_sum hh hp reg (fun x hm => large x (mem_filter.mp hm).1)
    (fun x hm => hr x (mem_filter.mp hm).1 (mem_filter.mp hm).2)
  have split : (∑ x∈irr, (x:ℚ)⁻¹)+(∑ x∈reg, (x:ℚ)⁻¹)=∑ x∈s, (x:ℚ)⁻¹ :=
    sum_filter_add_sum_filter_not _ _ _
  have inv := product_one_sub_errors s (fun x => (x:ℚ)⁻¹) (fun x hm =>
    inverse_mem_unit (by have := large x hm; omega))
  have low : (1-1/280-(5/4)*(7/6)/279:ℚ)≤∏ x∈s, (1-(x:ℚ)⁻¹) := by linarith
  have cancel : (∏ x∈s, primeAbundancyLimit x)*(∏ x∈s, (1-(x:ℚ)⁻¹))=1 := by
    rw [←prod_mul_distrib]
    exact prod_eq_one fun x hm => limit_mul_inverse (by have := large x hm; omega)
  apply (le_div_iff₀ (by norm_num)).mpr
  calc
    _ ≤ (∏ x∈s, primeAbundancyLimit x) * ∏ x∈s, (1-(x:ℚ)⁻¹) :=
      mul_le_mul_of_nonneg_left low (prod_nonneg fun x _ =>
        div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg (x-1)))
    _ = 1 := cancel

/-- Bounding all lost squares and the removed high component misses the full
residual interval already at the lower endpoint. -/
theorem sparse_removed_gap :
    (625/602:ℚ) * primeAbundancyLimit 78400 * (1/(1-1/280-(5/4)*(7/6)/279)) < 3900/3721 := by
  decide +kernel

end OddPerfect.FiveThirds
