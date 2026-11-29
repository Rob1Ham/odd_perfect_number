module

public import OddPerfect.FiveThirdsSquareGridBound
import all OddPerfect.FiveThirdsSquareGridBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import all OddPerfect.PomeranceAbundancy

/-!
# Geometric bounds for square outputs with several independent targets

BRANCH_MAP: ROOT. Rule out at most three additional high exponents when 131 and
21491 divide the number and the components at 5, 3 and 13 are exact.
-/

public section
namespace OddPerfect.FiveThirds

open Finset

/-- Weight of a tuple of output exponents. -/
@[expose] def monomialWeight {n : ℕ} (r : Fin n → ℚ) (a : Fin n → ℕ) : ℚ :=
  ∏ i, (r i)^(a i)

/-- A finite set of exponent tuples fits in a box, which has a factored geometric sum. -/
theorem monomialWeight_sum {n : ℕ} (r : Fin n → ℚ) (h0 : ∀ i, 0≤r i) (h1 : ∀ i, r i<1)
    (v : Finset (Fin n → ℕ)) : (∑ a∈v, monomialWeight r a) ≤ ∏ i, 1/(1-r i) := by
  classical
  let box (i : Fin n) := range (v.sup (fun a => a i)+1)
  have sub : v⊆Fintype.piFinset box := by
    intro a ha
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=fun a => a i) ha))
  calc
    (∑ a∈v, monomialWeight r a) ≤ ∑ a∈Fintype.piFinset box, monomialWeight r a :=
      sum_le_sum_of_subset_of_nonneg sub fun a _ _ => prod_nonneg (fun i _ => pow_nonneg (h0 i) _)
    _ = ∏ i, ∑ j∈box i, (r i)^j := (prod_univ_sum box (fun i j => (r i)^j)).symm
    _ ≤ _ := by
      apply prod_le_prod₀ (fun i _ => sum_nonneg (fun j _ => pow_nonneg (h0 i) _))
      intro i _
      simpa [box] using geometric_interval_bound (h0 i) (h1 i) (Nat.zero_le (v.sup (fun a => a i)+1))

/-- Pay a constant per central tuple. Bound the rest by the entire geometric mass
minus the mass already assigned to the center, even if some central tuples never occur. -/
theorem sum_le_clip_finite {α : Type*} [DecidableEq α] (central sample : Finset α)
    (w f : α → ℚ) (cap mass : ℚ) (hc : 0≤cap)
    (hcap : ∀ a∈sample, f a≤cap) (hw : ∀ a∈sample, f a≤w a)
    (hmass : ∀ v : Finset α, (∑ a∈v, w a)≤mass) :
    (∑ a∈sample, f a) ≤ central.card*cap + (mass-∑ a∈central, w a) := by
  have split := sum_sdiff (f:=f) (inter_subset_left (s₁:=sample) (s₂:=central))
  have d : Disjoint (sample \ (sample ∩ central)) central := by
    rw [disjoint_left]
    intro a ha hac
    exact (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨(mem_sdiff.mp ha).1,hac⟩)
  have tail := hmass ((sample \ (sample ∩ central))∪central)
  rw [sum_union d] at tail
  have ct : (∑ a∈sample∩central, f a) ≤ central.card*cap := calc
    _ ≤ ∑ _a∈sample∩central, cap := sum_le_sum (fun a ha => hcap a (mem_inter.mp ha).1)
    _ = ((sample∩central).card : ℚ)*cap := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) hc
  have rest : (∑ a∈sample\(sample∩central), f a) ≤ ∑ a∈sample\(sample∩central), w a :=
    sum_le_sum (fun a ha => hw a (mem_sdiff.mp ha).1)
  linarith


private theorem inv_le_monomial {n x : ℕ} (sc tgt : Fin n → ℕ) (a : Fin n → ℕ)
    (hx : 0<x) (hs : ∀ i, 1<sc i) (hst : ∀ i, (sc i)^2≤tgt i)
    (he : x^2+x+1=∏ i, (tgt i)^(a i)) :
    (x:ℚ)⁻¹ ≤ monomialWeight (fun i => 1/(sc i:ℚ)) a := by
  have hsq : (∏ i, (sc i)^(a i))^2 ≤ ∏ i, (tgt i)^(a i) := by
    rw [← Finset.prod_pow]
    apply prod_le_prod₀ (by intros; omega)
    intro i _
    rw [pow_right_comm]
    exact Nat.pow_le_pow_left (hst i) _
  have hv : (∏ i, (sc i)^(a i))≤x := by
    by_contra! hl
    have hh := Nat.pow_le_pow_left (Nat.succ_le_of_lt hl) 2
    rw [←he] at hsq
    nlinarith
  have hq : (∏ i, (sc i:ℚ)^(a i))≤x := by exact_mod_cast hv
  have pos : 0<(∏ i, (sc i:ℚ)^(a i)) :=
    prod_pos (fun i _ => pow_pos (by exact_mod_cast (Nat.zero_lt_of_lt (hs i))) _)
  have hi := inv_anti₀ pos hq
  simpa only [monomialWeight,one_div,inv_pow,prod_inv_distrib] using hi

/-- A finite central region and the full geometric mass cover every large square,
with no bound on prime sizes, the size of the support or any exponent. -/
theorem quadratic_sum_le_clip {n : ℕ} (sc tgt : Fin n → ℕ) (central : Finset (Fin n→ℕ))
    (s : Finset ℕ) (hs : ∀ i, 1<sc i) (hst : ∀ i, (sc i)^2≤tgt i)
    (hl : ∀ x∈s, 10000<x)
    (hrep : ∀ x∈s, ∃ a : Fin n → ℕ, x^2+x+1 = ∏ i, (tgt i)^(a i)) :
    (∑ x∈s, (x:ℚ)⁻¹) ≤ central.card*(1/10000 : ℚ) +
      ((∏ i, 1/(1-1/(sc i:ℚ))) - ∑ a∈central, monomialWeight (fun i => 1/(sc i:ℚ)) a) := by
  classical
  let w := monomialWeight (fun i => 1/(sc i:ℚ))
  let clip (a : Fin n → ℕ) := min (1/10000:ℚ) (w a)
  have choices (x : ℕ) : ∃ a : Fin n → ℕ, x∈s → x^2+x+1=∏ i, (tgt i)^(a i) := by
    by_cases hm : x∈s
    · obtain ⟨a,ha⟩ := hrep x hm
      exact ⟨a,fun _ => ha⟩
    · exact ⟨fun _ => 0,fun h => (hm h).elim⟩
  choose f hf using choices
  have inj : Set.InjOn f s := by
    intro x hx y hy hyx
    apply quadratic_injective
    rw [hf x hx,hf y hy,hyx]
  have hscale (i) : (1:ℚ)<sc i := by exact_mod_cast hs i
  have hr0 (i) : (0:ℚ)≤1/(sc i:ℚ) := div_nonneg (by norm_num) (by linarith [hscale i])
  have hr1 (i) : (1:ℚ)/(sc i:ℚ)<1 := (div_lt_iff₀ (by linarith [hscale i])).mpr (by simpa using hscale i)
  calc
    _ ≤ ∑ x∈s, clip (f x) := by
      apply sum_le_sum
      intro x hm
      have big := hl x hm
      exact le_min (by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast big.le))
        (inv_le_monomial sc tgt (f x) (by omega) hs hst (hf x hm))
    _ = ∑ a∈s.image f, clip a := (sum_image inj).symm
    _ ≤ _ := sum_le_clip_finite central _ w clip _ _ (by norm_num)
      (fun a _ => min_le_left _ _) (fun a _ => min_le_right _ _)
      (monomialWeight_sum _ hr0 hr1)


/-- Include the exceptional bases and pass from reciprocal deficit to abundancy. -/
theorem quadratic_product_bound {n : ℕ} (sc tgt : Fin n → ℕ) (central : Finset (Fin n→ℕ))
    (s exc : Finset ℕ) (b : ℚ) (hb : 0<b) (hexc : exc.card≤1)
    (hs : ∀ i, 1<sc i) (hst : ∀ i, (sc i)^2≤tgt i) (hl : ∀ x∈s, 10000<x)
    (hrep : ∀ x∈s, x∉exc → ∃ a : Fin n → ℕ, x^2+x+1 = ∏ i, (tgt i)^(a i))
    (gap : 1/10000 + central.card*(1/10000 : ℚ) +
      ((∏ i, 1/(1-1/(sc i:ℚ))) - ∑ a∈central, monomialWeight (fun i => 1/(sc i:ℚ)) a) ≤ 1-1/b) :
    (∏ x∈s, primeAbundancyLimit x) ≤ b := by
  let reg := s.filter fun x => x∉exc
  let irr := s.filter fun x => x∈exc
  have ci : irr.card≤1 := (card_le_card (show irr⊆exc from fun x hx => (mem_filter.mp hx).2)).trans hexc
  have ei := reciprocal_sum_by_card irr 1 ci (fun x hx => hl x (mem_filter.mp hx).1)
  have er := quadratic_sum_le_clip sc tgt central reg hs hst (fun x hx => hl x (mem_filter.mp hx).1)
    (fun x hx => hrep x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  have split : (∑ x∈irr, (x:ℚ)⁻¹)+(∑ x∈reg, (x:ℚ)⁻¹)=∑ x∈s, (x:ℚ)⁻¹ :=
    sum_filter_add_sum_filter_not _ _ _
  have lower := product_one_sub_errors s (fun x => (x:ℚ)⁻¹) (fun x hx =>
    inverse_mem_unit (by have := hl x hx; omega))
  have low : 1/b≤∏ x∈s, (1-(x:ℚ)⁻¹) := by push_cast at ei; linarith
  have cancel : (∏ x∈s, primeAbundancyLimit x)*(∏ x∈s, (1-(x:ℚ)⁻¹))=1 := by
    rw [←prod_mul_distrib]
    exact prod_eq_one fun x hx => limit_mul_inverse (by have := hl x hx; omega)
  have ub := mul_le_mul_of_nonneg_left low (show 0 ≤ ∏ x∈s, primeAbundancyLimit x from
    prod_nonneg fun x _ => div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg (x-1)))
  rw [cancel,mul_one_div,div_le_iff₀ hb,one_mul] at ub
  exact ub

/-- Exponent tuples with 5^a * 7^c * 130^d at most 10000. -/
private def center3 : Finset (Fin 3 → ℕ) :=
  ([![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1], ![0,2,0],
    ![0,2,1], ![0,3,0], ![0,4,0], ![1,0,0], ![1,0,1],
    ![1,1,0], ![1,1,1], ![1,2,0], ![1,3,0], ![2,0,0],
    ![2,0,1], ![2,1,0], ![2,2,0], ![2,3,0], ![3,0,0],
    ![3,1,0], ![3,2,0], ![4,0,0], ![4,1,0], ![5,0,0]] : List (Fin 3 → ℕ)).toFinset

theorem variable_grid3_product (s exc : Finset ℕ) {h : ℕ} (hh : 29≤h) (hexc : exc.card≤1)
    (hl : ∀ x∈s, 10000<x)
    (hrep : ∀ x∈s, x∉exc → ∃ a c d : ℕ, x^2+x+1 = h^a*61^c*17293^d) :
    (∏ x∈s, primeAbundancyLimit x) ≤ (100000:ℚ)/99617 := by
  refine quadratic_product_bound ![5,7,130] ![h,61,17293] center3 s exc _ (by norm_num) hexc
    (by intro i; fin_cases i <;> decide) ?_ hl ?_ ?_
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_succ]; omega
  · intro x hx hn
    obtain ⟨a,c,d,he⟩ := hrep x hx hn
    exact ⟨![a,c,d],by simpa [Fin.prod_univ_succ,mul_assoc] using he⟩
  · decide +kernel

/-- Exponent tuples with 7^a * 20^c * 130^d * 1000^e at most 10000. -/
private def center4 : Finset (Fin 4 → ℕ) :=
  ([![0,0,0,0], ![0,0,0,1], ![0,0,1,0], ![0,1,0,0], ![0,1,1,0],
    ![0,2,0,0], ![0,3,0,0], ![1,0,0,0], ![1,0,0,1], ![1,0,1,0],
    ![1,1,0,0], ![1,2,0,0], ![2,0,0,0], ![2,0,1,0], ![2,1,0,0],
    ![3,0,0,0], ![3,1,0,0], ![4,0,0,0]] : List (Fin 4 → ℕ)).toFinset

theorem variable_grid4_product (s exc : Finset ℕ) (hexc : exc.card≤1)
    (hl : ∀ x∈s, 10000<x)
    (hrep : ∀ x∈s, x∉exc → ∃ a c d e : ℕ, x^2+x+1 = 61^a*421^c*17293^d*1097113^e) :
    (∏ x∈s, primeAbundancyLimit x) ≤ (100:ℚ)/99 := by
  refine quadratic_product_bound ![7,20,130,1000] ![61,421,17293,1097113] center4 s exc _ (by norm_num) hexc
    (by intro i; fin_cases i <;> decide) ?_ hl ?_ ?_
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_succ]
  · intro x hx hn
    obtain ⟨a,c,d,e,he⟩ := hrep x hx hn
    exact ⟨![a,c,d,e],by simpa [Fin.prod_univ_succ,mul_assoc] using he⟩
  · decide +kernel

end OddPerfect.FiveThirds
