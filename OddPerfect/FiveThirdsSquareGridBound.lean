module

public import OddPerfect.PomeranceAbundancy
import all OddPerfect.PomeranceAbundancy
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.GeomSum

/-!
# Uniform abundancy of large square bases in the five-thirds branch

BRANCH_MAP: ROOT, exact 61⁴. Outside at most four exceptional bases, the
quadratic outputs use only h and 17293. Each exponent pair specifies at most
one base. Geometric tails therefore bound the total contribution without an
upper bound on either exponent, the number of bases, or the prime h.
-/

public section

namespace OddPerfect.FiveThirds

open Finset

private def gridWeight (a : ℕ×ℕ) : ℚ :=
  (1/5 : ℚ)^a.1 * (1/130 : ℚ)^a.2

private theorem geometric_interval_bound {r : ℚ} (hr : 0≤r) (hr1 : r<1)
    {m n : ℕ} (hmn : m≤n) :
    (∑ i ∈ Ico m n, r^i) ≤ r^m/(1-r) := by
  rw [le_div_iff₀ (sub_pos.mpr hr1),geom_sum_Ico_mul_neg _ hmn]
  exact sub_le_self _ (pow_nonneg hr _)

private theorem weight_sum_strip (v : Finset (ℕ×ℕ)) (c d : ℕ)
    (hb : ∀ a∈v, c≤a.1 ∧ d≤a.2) :
    (∑ a∈v, gridWeight a) ≤
      ((1/5:ℚ)^c/(1-1/5))*((1/130:ℚ)^d/(1-1/130)) := by
  let C := v.sup Prod.fst+c+1
  let D := v.sup Prod.snd+d+1
  have hC : c≤C := by dsimp [C]; omega
  have hD : d≤D := by dsimp [D]; omega
  have sub : v ⊆ Ico c C ×ˢ Ico d D := by
    intro a ha
    have hx := Finset.le_sup (f:=Prod.fst) ha
    have hy := Finset.le_sup (f:=Prod.snd) ha
    obtain ⟨hc,hd⟩ := hb a ha
    apply mem_product.mpr
    exact ⟨mem_Ico.mpr ⟨hc,by dsimp [C]; omega⟩,mem_Ico.mpr ⟨hd,by dsimp [D]; omega⟩⟩
  calc
    (∑ a∈v, gridWeight a) ≤ ∑ a∈Ico c C ×ˢ Ico d D, gridWeight a :=
      sum_le_sum_of_subset_of_nonneg sub fun a _ _ => by unfold gridWeight; positivity
    _ = (∑ i∈Ico c C, (1/5:ℚ)^i)*(∑ j∈Ico d D, (1/130:ℚ)^j) := by
      rw [sum_product,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      rfl
    _ ≤ _ := mul_le_mul (geometric_interval_bound (by norm_num) (by norm_num) hC)
      (geometric_interval_bound (by norm_num) (by norm_num) hD)
      (sum_nonneg fun j _ => by positivity) (div_nonneg (by positivity) (by norm_num))

private theorem inv_le_weight {x h : ℕ} (hh : 29≤h) (hx : 0<x) (a : ℕ×ℕ)
    (he : x^2+x+1=h^a.1*17293^a.2) : (x:ℚ)⁻¹≤gridWeight a := by
  have hs : (5^a.1*130^a.2)^2≤h^a.1*17293^a.2 := by
    rw [mul_pow,pow_right_comm (5:ℕ) a.1 2,pow_right_comm (130:ℕ) a.2 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 5^2≤h) _)
      (Nat.pow_le_pow_left (by decide : 130^2≤17293) _)
  have hv : 5^a.1*130^a.2≤x := by
    by_contra! hl
    have h' := Nat.pow_le_pow_left (by omega : x+1≤5^a.1*130^a.2) 2
    rw [←he] at hs
    nlinarith
  have hq : (5:ℚ)^a.1*130^a.2≤x := by exact_mod_cast hv
  have hinv := inv_anti₀ (by positivity) hq
  simpa only [gridWeight,mul_inv_rev,←inv_pow,one_div,mul_comm] using hinv

private theorem quadratic_injective {x y : ℕ} (he : x^2+x+1=y^2+y+1) : x=y := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · nlinarith [Nat.pow_le_pow_left h.le 2]
  · nlinarith [Nat.pow_le_pow_left h.le 2]

private theorem reciprocal_sum_by_card (s : Finset ℕ) (n : ℕ) (hc : s.card≤n)
    (hx : ∀ x∈s, 10000<x) : (∑ x∈s, (x:ℚ)⁻¹) ≤ n/10000 := by
  calc
    (∑ x∈s, (x:ℚ)⁻¹) ≤ ∑ _x∈s, (1/10000:ℚ) := by
      apply sum_le_sum
      intro x hm
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast (hx x hm).le)
    _ = (s.card:ℚ)/10000 := by simp [div_eq_mul_inv]
    _ ≤ _ := by gcongr

private theorem regular_reciprocal_sum (s : Finset ℕ) {h : ℕ} (hh : 29≤h)
    (hx : ∀ x∈s, 10000<x) (hrep : ∀ x∈s, ∃ c d : ℕ, x^2+x+1=h^c*17293^d) :
    (∑ x∈s, (x:ℚ)⁻¹) ≤
      24/10000 + (5/4)*(130/129)*((1/5)^8+(1/130)^3) := by
  classical
  have choices (x : ℕ) : ∃ a : ℕ×ℕ, x∈s → x^2+x+1=h^a.1*17293^a.2 := by
    by_cases hm : x∈s
    · obtain ⟨c,d,he⟩ := hrep x hm
      exact ⟨(c,d),fun _ => he⟩
    · exact ⟨(0,0),fun hs => (hm hs).elim⟩
  choose f hf using choices
  have hinj : Set.InjOn f s := by
    intro x hx y hy he
    apply quadratic_injective
    rw [hf x hx,hf y hy,he]
  have strip (t : Finset ℕ) (ht : t⊆s) (c d : ℕ)
      (hcd : ∀ x∈t, c≤(f x).1 ∧ d≤(f x).2) :
      (∑ x∈t, (x:ℚ)⁻¹) ≤ ((1/5:ℚ)^c/(1-1/5))*((1/130:ℚ)^d/(1-1/130)) := by
    calc
      (∑ x∈t, (x:ℚ)⁻¹) ≤ ∑ x∈t, gridWeight (f x) := by
        apply sum_le_sum
        intro x hm
        exact inv_le_weight hh (by have := hx x (ht hm); omega) _ (hf x (ht hm))
      _ = ∑ a∈t.image f, gridWeight a := (sum_image (hinj.mono ht)).symm
      _ ≤ _ := weight_sum_strip _ c d (by
        intro a ha
        obtain ⟨x,hm,rfl⟩ := mem_image.mp ha
        exact hcd x hm)
  let low := s.filter fun x => (f x).1<8
  let high := s.filter fun x => ¬(f x).1<8
  let box := low.filter fun x => (f x).2<3
  let edge := low.filter fun x => ¬(f x).2<3
  have hlow : low⊆s := filter_subset _ _
  have hbox : box⊆s := (filter_subset _ _).trans hlow
  have hcard : box.card≤24 := by
    have hc : box.card≤(range 8 ×ˢ range 3).card := card_le_card_of_injOn f (by
      intro x hm
      obtain ⟨hl,hd⟩ := mem_filter.mp hm
      exact mem_product.mpr ⟨mem_range.mpr (mem_filter.mp hl).2,mem_range.mpr hd⟩) (hinj.mono hbox)
    simpa using hc
  have bi := reciprocal_sum_by_card box 24 hcard (fun x hm => hx x (hbox hm))
  have be := strip edge ((filter_subset _ _).trans hlow) 0 3 (by
    intro x hm
    exact ⟨Nat.zero_le _,Nat.le_of_not_gt (mem_filter.mp hm).2⟩)
  have bh := strip high (filter_subset _ _) 8 0 (by
    intro x hm
    exact ⟨Nat.le_of_not_gt (mem_filter.mp hm).2,Nat.zero_le _⟩)
  have split₁ : (∑ x∈low, (x:ℚ)⁻¹)+(∑ x∈high, (x:ℚ)⁻¹)=∑ x∈s, (x:ℚ)⁻¹ :=
    sum_filter_add_sum_filter_not _ _ _
  have split₂ : (∑ x∈box, (x:ℚ)⁻¹)+(∑ x∈edge, (x:ℚ)⁻¹)=∑ x∈low, (x:ℚ)⁻¹ :=
    sum_filter_add_sum_filter_not _ _ _
  rw [←split₁,←split₂]
  exact (add_le_add (add_le_add bi be) bh).trans (by norm_num)

/-- Arbitrarily many large square bases with these outputs have total reciprocal
sum below three thousandths. Up to four exceptions may have arbitrary outputs. -/
theorem square_grid_large_reciprocal_bound (s exceptional : Finset ℕ) {h : ℕ} (hh : 29≤h)
    (he : exceptional.card≤4) (hx : ∀ x∈s, 10000<x)
    (hrep : ∀ x∈s, x∉exceptional → ∃ c d : ℕ, x^2+x+1=h^c*17293^d) :
    (∑ x∈s, (x:ℚ)⁻¹) ≤ 3/1000 := by
  let exc := s.filter fun x => x∈exceptional
  let reg := s.filter fun x => x∉exceptional
  have hc : exc.card≤4 := (card_le_card (show exc⊆exceptional by
    intro x hm; exact (mem_filter.mp hm).2)).trans he
  have small := reciprocal_sum_by_card exc 4 hc (fun x hm => hx x (mem_filter.mp hm).1)
  have rem := regular_reciprocal_sum reg hh (fun x hm => hx x (mem_filter.mp hm).1)
    (fun x hm => hrep x (mem_filter.mp hm).1 (mem_filter.mp hm).2)
  have sp : (∑ x∈exc, (x:ℚ)⁻¹)+(∑ x∈reg, (x:ℚ)⁻¹)=∑ x∈s, (x:ℚ)⁻¹ :=
    sum_filter_add_sum_filter_not _ _ _
  rw [←sp]
  exact (add_le_add small rem).trans (by norm_num)

/-- Uniform upper bound on the limiting abundancy product of all large square
bases. The exceptional set may contain bases outside the chosen finite set. -/
theorem square_grid_large_product_bound (s exceptional : Finset ℕ) {h : ℕ} (hh : 29≤h)
    (he : exceptional.card≤4) (hx : ∀ x∈s, 10000<x)
    (hrep : ∀ x∈s, x∉exceptional → ∃ c d : ℕ, x^2+x+1=h^c*17293^d) :
    (∏ x∈s, primeAbundancyLimit x) ≤ (1000:ℚ)/997 := by
  have herr := square_grid_large_reciprocal_bound s exceptional hh he hx hrep
  have inv := product_one_sub_errors s (fun x => (x:ℚ)⁻¹) (fun x hm =>
    inverse_mem_unit (by have := hx x hm; omega))
  have lower : (997/1000:ℚ) ≤ ∏ x∈s, (1-(x:ℚ)⁻¹) := (by linarith : (997/1000:ℚ) ≤
    1-∑ x∈s, (x:ℚ)⁻¹).trans inv
  have cancel : (∏ x∈s, primeAbundancyLimit x)*(∏ x∈s, (1-(x:ℚ)⁻¹))=1 := by
    rw [←prod_mul_distrib]
    exact prod_eq_one fun x hm => limit_mul_inverse (by have := hx x hm; omega)
  have bound := mul_le_mul_of_nonneg_left lower (show 0 ≤ ∏ x∈s, primeAbundancyLimit x by
    exact prod_nonneg fun x _ => div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg (x-1)))
  rw [cancel] at bound
  linarith

end OddPerfect.FiveThirds
