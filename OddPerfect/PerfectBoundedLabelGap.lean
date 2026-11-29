module

public import OddPerfect.ProductGap
import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A uniform gap for boundedly many adjacent fractions

BRANCH_MAP: ROOT. Closure argument: Bound the Kth selected prime for fixed K
and a fixed number of exceptions using a uniform gap for the proper head.

If all labels fit below a cutoff, the integer denominator bounds the
separation from two. Otherwise discarding every label above the cutoff
leaves a shorter product to which the induction hypothesis applies. The
cutoff is chosen before any labels are given.
-/

public section
namespace OddPerfect
open Finset

private theorem adjacent_product_stability {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    {e : ℚ} (he : 0 ≤ e) (h : ∀ i ∈ s, |f i| ≤ 2 ∧ |g i| ≤ 2 ∧ |f i-g i| ≤ e) :
    |s.prod f - s.prod g| ≤ 4^s.card * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert i s hi ih =>
    have old (j : ι) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    have ⟨_,gi,di⟩ := h i (mem_insert_self i s)
    have pf : |s.prod f| ≤ (4:ℚ)^s.card := by
      rw [abs_prod]
      calc
        _ ≤ ∏ _j ∈ s, (4:ℚ) := prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j hj => (old j hj).1.trans (by norm_num))
        _ = _ := prod_const _
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, pow_succ]
    calc
      _ = |(f i - g i) * s.prod f + g i * (s.prod f - s.prod g)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ e * 4^s.card + 2 * (4^s.card * e) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul di pf (abs_nonneg _) he)
          (mul_le_mul gi (ih old) (abs_nonneg _) (by norm_num))
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ (4:ℚ)^s.card) he]

private theorem adjacent_ratio_arithmetic {l a b : ℕ}
    (h : 1 < l ∧ ((a=l ∧ b=l-1) ∨ (a=l-1 ∧ b=l))) :
    0 < b ∧ b ≤ l ∧ |(a:ℚ)/b| ≤ 2 ∧ |(a:ℚ)/b-1| = 1/(b:ℚ) := by
  have hb : 0 < b := by rcases h with ⟨_,e|e⟩ <;> omega
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  refine ⟨hb, (by rcases h with ⟨_,e|e⟩ <;> omega), ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ hb']
    exact_mod_cast (show a ≤ 2*b by rcases h with ⟨_,e|e⟩ <;> omega)
  · have gap : a=b+1 ∨ b=a+1 := by rcases h with ⟨_,e|e⟩ <;> omega
    have one : |(a:ℚ)-(b:ℚ)|=1 := by
      rcases gap with hi|hi
      · rw [hi]; push_cast; simp
      · rw [hi]; push_cast; ring_nf; norm_num
    rw [show (a:ℚ)/b-1=((a:ℚ)-(b:ℚ))/b by field_simp, abs_div, one, abs_of_nonneg hb'.le]

private theorem natural_ratio_gap {a b : ℕ} (hb : 0 < b) (hne : a ≠ 2*b) :
    1/(b:ℚ) ≤ |(a:ℚ)/b-2| := by
  have pos : (0:ℚ)<b := by exact_mod_cast hb
  rw [show (a:ℚ)/b-2=((a:ℚ)-2*b)/b by field_simp, abs_div, abs_of_nonneg pos.le]
  apply div_le_div_of_nonneg_right _ pos.le
  rcases lt_or_gt_of_ne hne with lt|gt
  · have sep : (a:ℚ)+1 ≤ 2*b := by exact_mod_cast lt
    exact (by linarith : (1:ℚ) ≤ -((a:ℚ)-2*b)).trans (neg_le_abs _)
  · have sep : 2*(b:ℚ)+1 ≤ a := by exact_mod_cast gt
    exact (by linarith : (1:ℚ) ≤ (a:ℚ)-2*b).trans (le_abs_self _)

universe u

/-- A uniform gap from two for at most `k` adjacent fractions, provided
no numerical prefix balances. Multiple indices may carry the same label. -/
theorem bounded_adjacent_label_gap (k : ℕ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ {ι : Type u} (s : Finset ι) (label a b : ι → ℕ),
      s.card ≤ k →
      (∀ i ∈ s, 1 < label i ∧
        ((a i=label i ∧ b i=label i-1) ∨ (a i=label i-1 ∧ b i=label i))) →
      (∀ t : ℕ, (s.filter (fun i => label i ≤ t)).prod a ≠
          2*(s.filter (fun i => label i ≤ t)).prod b) →
      δ ≤ |((s.prod a : ℕ):ℚ)/(s.prod b : ℕ)-2| := by
  classical
  induction k with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    intro ι s label a b card _ _
    have eq : s=∅ := card_eq_zero.mp (by omega)
    norm_num [eq]
  | succ k ih =>
    obtain ⟨δ, hδ, shorter⟩ := ih
    obtain ⟨D, high⟩ := exists_nat_gt (max 1 (2 * (4:ℚ)^(k+1)/δ))
    have d1 : (1:ℚ) ≤ D := (le_max_left _ _).trans high.le
    have dpos : (0:ℚ) < D := zero_lt_one.trans_le d1
    have d1n : 1 ≤ D := by exact_mod_cast d1
    have room := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans high.le)
    have budget : (4:ℚ)^(k+1)*(1/(D:ℚ)) ≤ δ/2 := by
      rw [mul_one_div, div_le_div_iff₀ dpos (by norm_num)]
      linarith
    refine ⟨min (1/(D:ℚ)^(k+1)) (δ/2), lt_min (by positivity) (by positivity), ?_⟩
    intro ι s label a b card pair hprefix
    let T := s.filter (fun i => label i ≤ D)
    have sub : T ⊆ s := filter_subset _ _
    let f (i : ι) := (a i:ℚ)/(b i:ℚ)
    have ratio (U : Finset ι) : U.prod f = ((U.prod a : ℕ):ℚ)/(U.prod b : ℕ) := by
      simp only [f, prod_div_distrib, Nat.cast_prod]
    by_cases eq : T=s
    · have ne := hprefix D
      change T.prod a ≠ 2*T.prod b at ne
      rw [eq] at ne
      have bpos : 0 < s.prod b := prod_pos (fun i hi => (adjacent_ratio_arithmetic (pair i hi)).1)
      have bounded : s.prod b ≤ D^(k+1) := by
        calc
          _ ≤ ∏ _i ∈ s, D := prod_le_prod₀ (fun i _ => Nat.zero_le _) (fun i hi =>
            (adjacent_ratio_arithmetic (pair i hi)).2.1.trans ((mem_filter.mp (eq.symm ▸ hi : i∈T)).2))
          _ = D^s.card := prod_const _
          _ ≤ _ := Nat.pow_le_pow_right d1n card
      apply (min_le_left _ _).trans
      have denPos : (0:ℚ) < (s.prod b : ℕ) := by exact_mod_cast bpos
      have denBound : ((s.prod b : ℕ):ℚ) ≤ (D:ℚ)^(k+1) := by exact_mod_cast bounded
      apply (div_le_div_of_nonneg_left (by norm_num) denPos denBound).trans
      exact natural_ratio_gap bpos ne
    · have less : T.card ≤ k := by have h := card_lt_card (ssubset_of_subset_of_ne sub eq); omega
      have tp (t : ℕ) : T.filter (fun i => label i ≤ t) = s.filter (fun i => label i ≤ min D t) := by
        ext i
        simp only [T, mem_filter, le_min_iff, and_assoc]
      have cut := shorter T label a b less (fun i hi => pair i (sub hi))
        (fun t => by rw [tp]; exact hprefix (min D t))
      rw [← ratio T] at cut
      let g (i : ι) := if label i ≤ D then f i else 1
      have changeProd := adjacent_product_stability s f g (by positivity : (0:ℚ) ≤ 1/D) (by
        intro i hi
        obtain ⟨_,_,hf,dist⟩ := adjacent_ratio_arithmetic (pair i hi)
        refine ⟨hf,?_⟩
        by_cases small : label i ≤ D
        · simpa [g,small] using hf
        · have bD : D ≤ b i := by rcases pair i hi with ⟨_,e|e⟩ <;> omega
          simp only [g,small,ite_false,abs_one]
          refine ⟨by norm_num,?_⟩
          change |(a i:ℚ)/(b i:ℚ)-1| ≤ _
          rw [dist]
          exact div_le_div_of_nonneg_left (by norm_num) dpos (by exact_mod_cast bD))
      have same : s.prod g = T.prod f := by simp only [g,T,prod_filter]
      rw [same] at changeProd
      have step := changeProd.trans ((mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 4) card) (by positivity)).trans budget)
      have tri := abs_sub_le (T.prod f) (s.prod f) 2
      rw [abs_sub_comm (T.prod f) (s.prod f)] at tri
      rw [← ratio s]
      exact (min_le_right _ _).trans (by linarith)

end OddPerfect
