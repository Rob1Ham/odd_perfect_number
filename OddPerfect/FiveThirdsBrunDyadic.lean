module

public import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Summability from counting bounds on dyadic intervals

BRANCH_MAP: ROOT. Closure argument: Bound the eligible ordinary prime count
by a convergent reciprocal sieve, so every exact-five two-high candidate
intersects a fixed finite set of ordinary bases.

Each dyadic shell is half-open on the right. The indices of the shells are
grouped into the half-open intervals between consecutive seventeenth powers.
-/

public section
namespace OddPerfect.FiveThirds
open Finset Filter

private theorem summable_from_consecutive_intervals (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (a : ℕ → ℕ) (inc : ∀ j, a j ≤ a (j+1))
    (cofinal : ∀ n, n ≤ a n)
    (hs : Summable (fun j => ∑ i ∈ Ico (a j) (a (j+1)), f i)) : Summable f := by
  let b (j : ℕ) := ∑ i ∈ Ico (a j) (a (j+1)), f i
  have telescope (n : ℕ) :
      (∑ i ∈ range (a n), f i) = (∑ i ∈ range (a 0), f i) + ∑ j ∈ range n, b j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← sum_range_add_sum_Ico f (inc n), ih, sum_range_succ, add_assoc]
  apply summable_of_sum_range_le (c := (∑ i ∈ range (a 0), f i) + ∑' j, b j) hf
  intro n
  calc
    _ ≤ ∑ i ∈ range (a n), f i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (cofinal n)) fun i _ _ => hf i
    _ = _ := telescope n
    _ ≤ _ := add_le_add_right (hs.sum_le_tsum _ (fun j _ => sum_nonneg fun i _ => hf i)) _

private theorem dyadic_shell_count (eligible : ℕ → Prop) [DecidablePred eligible] (n : ℕ) :
    (∑ x ∈ Ico (2^n) (2^(n+1)), if eligible x then (x : ℝ)⁻¹ else 0) ≤
      (((range (2^(n+1))).filter eligible).card : ℝ) / (2 : ℝ)^n := by
  have incl : Ico (2^n) (2^(n+1)) ⊆ range (2^(n+1)) :=
    fun _ hx => mem_range.mpr (mem_Ico.mp hx).2
  calc
    _ ≤ ∑ x ∈ Ico (2^n) (2^(n+1)), if eligible x then ((2 : ℝ)^n)⁻¹ else 0 := by
      apply sum_le_sum
      intro x hx
      split_ifs
      · apply inv_anti₀ (by positivity)
        exact_mod_cast (mem_Ico.mp hx).1
      · exact le_rfl
    _ ≤ ∑ x ∈ range (2^(n+1)), if eligible x then ((2 : ℝ)^n)⁻¹ else 0 :=
      sum_le_sum_of_subset_of_nonneg incl (fun x _ _ => by split_ifs <;> positivity)
    _ = _ := by rw [← sum_filter]; simp [div_eq_mul_inv]

private theorem seventeen_block_card {m : ℕ} (hm : 1 ≤ m) :
    ((Ico (m^17) ((m+1)^17)).card : ℝ) ≤ (17 * 2^16 : ℝ) * (m : ℝ)^16 := by
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : (m : ℝ) ≤ m+1 := by linarith
  have hm2 : (m : ℝ)+1 ≤ 2*m := by linarith
  have diff := abs_pow_sub_pow_le ((m : ℝ)+1) (m : ℝ) 17
  have nonneg : 0 ≤ ((m : ℝ)+1)^17-(m : ℝ)^17 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hm0 hr 17)
  rw [abs_of_nonneg nonneg, show (m : ℝ)+1-m=1 by ring, abs_one,
    abs_of_nonneg (hm0.trans hr), abs_of_nonneg hm0, max_eq_left hr] at diff
  rw [Nat.card_Ico, Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ _) 17)]
  push_cast
  calc
    _ ≤ 17 * ((m : ℝ)+1)^16 := by simpa using diff
    _ ≤ 17 * (2*(m : ℝ))^16 := by gcongr
    _ = _ := by ring

/-- A uniform dyadic counting bound by `C/m^18` for each exponent from
`m^17` through `(m+1)^17-1` implies summability of eligible reciprocals. -/
theorem brun_dyadic_summable (eligible : ℕ → Prop) [DecidablePred eligible] {C : ℝ}
    (hC : 0 ≤ C) (counts : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m^17 ≤ n → n < (m+1)^17 →
      (((range (2^(n+1))).filter eligible).card : ℝ) / (2 : ℝ)^n ≤ C / (m : ℝ)^18) :
    Summable (fun x : ℕ => if eligible x then (x : ℝ)⁻¹ else 0) := by
  let f (x : ℕ) : ℝ := if eligible x then (x : ℝ)⁻¹ else 0
  let d (n : ℕ) := ∑ x ∈ Ico (2^n) (2^(n+1)), f x
  let b (m : ℕ) := ∑ n ∈ Ico (m^17) ((m+1)^17), d n
  have hf (x : ℕ) : 0 ≤ f x := by dsimp [f]; split_ifs <;> positivity
  have hd (n : ℕ) : 0 ≤ d n := sum_nonneg fun x _ => hf x
  have hb (m : ℕ) : 0 ≤ b m := sum_nonneg fun n _ => hd n
  have series : Summable (fun m : ℕ => (17 * 2^16 * C) * ((m : ℝ)^2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left _
  have sb : Summable b := by
    apply series.of_norm_bounded_eventually_nat
    filter_upwards [counts, eventually_ge_atTop 1] with m hcount hm
    rw [Real.norm_eq_abs, abs_of_nonneg (hb m)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    calc
      _ ≤ ∑ _n ∈ Ico (m^17) ((m+1)^17), C / (m : ℝ)^18 :=
        sum_le_sum fun n hn => (dyadic_shell_count eligible n).trans
          (hcount n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2)
      _ = ((Ico (m^17) ((m+1)^17)).card : ℝ) * (C / (m : ℝ)^18) := by simp
      _ ≤ ((17 * 2^16 : ℝ) * (m : ℝ)^16) * (C / (m : ℝ)^18) :=
        mul_le_mul_of_nonneg_right (seventeen_block_card hm) (by positivity)
      _ = _ := by field_simp [hm0.ne']
  have sd : Summable d := summable_from_consecutive_intervals d hd (fun m => m^17)
    (fun m => Nat.pow_le_pow_left (Nat.le_succ _) _)
    (fun m => Nat.le_self_pow (by decide : 17 ≠ 0) m) sb
  exact summable_from_consecutive_intervals f hf (fun n => 2^n)
    (fun n => Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    (fun n => n.lt_two_pow_self.le) sd

end OddPerfect.FiveThirds
