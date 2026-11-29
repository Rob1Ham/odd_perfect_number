module

public import OddPerfect.FiveThirdsBrunDyadic
import all OddPerfect.FiveThirdsBrunDyadic
import Mathlib.Tactic.FieldSimp

/-!
# A uniform reciprocal tail for families of finite supports

BRANCH_MAP: ROOT. Closure argument: Bound the large-prime reciprocal
contribution uniformly over all odd perfect numbers to exclude escape of the
ordinary support beyond every finite bound.

Every member of the family is allowed its own final dyadic shell. The lower
endpoint is fixed before the member is chosen, using a single summable
majorant for its block masses.
-/

public section
namespace OddPerfect.FiveThirds
open Filter Finset

private theorem split_consecutive_sum (s : ℕ → ℕ) (inc : Monotone s)
    (f : ℕ → ℝ) {u v : ℕ} (h : u ≤ v) :
    (∑ i ∈ Ico (s u) (s v), f i) =
      ∑ j ∈ Ico u v, ∑ i ∈ Ico (s j) (s (j+1)), f i := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    rw [sum_Ico_succ_top huv, ← ih, sum_Ico_consecutive _ (inc huv) (inc v.le_succ)]

/-- Uniform upper bounds on the dyadic cumulative counts of finite supports
give a single reciprocal-tail cutoff for the entire family. -/
theorem brun_uniform_reciprocal_tail {A : Type*} (T : A → Finset ℕ)
    (counts : ∃ D : ℝ, 0 < D ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      m^17 ≤ n → n < (m+1)^17 → ∀ a : A,
        (((T a).filter (· < 2^(n+1))).card : ℝ)/(2:ℝ)^n ≤ D/(m:ℝ)^18) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ a : A,
      (∑ x ∈ (T a).filter (B < ·), (x:ℝ)⁻¹) < ε := by
  classical
  obtain ⟨D, hD, hcounts⟩ := counts
  obtain ⟨L, hL⟩ := eventually_atTop.mp hcounts
  let g (m : ℕ) := (17 * 2^16 * D) * ((m : ℝ)^2)⁻¹
  have hg : Summable g :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left _
  intro ε hε
  obtain ⟨E, small⟩ := summable_iff_vanishing_norm.mp hg ε hε
  let M := max L (E.sup id + 1)
  have hLM : L ≤ M := le_max_left _ _
  have hEM : E.sup id < M := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  let shell (n : ℕ) := 2^n
  let power (m : ℕ) := m^17
  have sm : Monotone shell := fun _ _ h => Nat.pow_le_pow_right (by decide) h
  have pm : Monotone power := fun _ _ h => Nat.pow_le_pow_left h _
  refine ⟨shell (power M), ?_⟩
  intro a
  let f (x : ℕ) := if x ∈ T a then (x:ℝ)⁻¹ else 0
  let d (n : ℕ) := ∑ x ∈ Ico (shell n) (shell (n+1)), f x
  have fpos (x : ℕ) : 0 ≤ f x := by dsimp [f]; split_ifs <;> positivity
  have shell_bound {m n : ℕ} (hm : M ≤ m) (hn : n ∈ Ico (power m) (power (m+1))) :
      d n ≤ D/(m:ℝ)^18 := by
    have eq : ((range (2^(n+1))).filter (· ∈ T a)) = (T a).filter (· < 2^(n+1)) := by
      ext x
      simp only [mem_filter, mem_range, and_comm]
    have c := dyadic_shell_count (· ∈ T a) n
    rw [eq] at c
    exact c.trans (hL m (hLM.trans hm) n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2 a)
  have block_bound {m : ℕ} (hm : M ≤ m) :
      (∑ n ∈ Ico (power m) (power (m+1)), d n) ≤ g m := by
    have hm1 : 1 ≤ m := by omega
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
    calc
      _ ≤ ∑ _n ∈ Ico (power m) (power (m+1)), D/(m:ℝ)^18 := sum_le_sum fun _ hn => shell_bound hm hn
      _ = ((Ico (m^17) ((m+1)^17)).card : ℝ) * (D/(m:ℝ)^18) := by simp [power]
      _ ≤ ((17 * 2^16 : ℝ) * (m:ℝ)^16) * (D/(m:ℝ)^18) :=
        mul_le_mul_of_nonneg_right (seventeen_block_card hm1) (by positivity)
      _ = _ := by dsimp [g]; field_simp [hm0.ne']
  let N := max M ((T a).sup id + 1)
  have hMN : M ≤ N := le_max_left _ _
  have upper {x : ℕ} (hx : x ∈ T a) : x < shell (power N) := by
    have xN : x < N := lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f:=id) hx)) (le_max_right _ _)
    exact (xN.trans_le (Nat.le_self_pow (by decide : 17 ≠ 0) N)).trans (power N).lt_two_pow_self
  have apart : Disjoint (Ico M N) E := disjoint_left.mpr fun x hx he =>
    (hEM.trans_le (mem_Ico.mp hx).1).not_ge (le_sup (f:=id) he)
  calc
    _ = ∑ x ∈ (T a).filter (shell (power M) < ·), f x :=
      sum_congr rfl fun x hx => (ite_eq_left (mem_filter.mp hx).1).symm
    _ ≤ ∑ x ∈ Ico (shell (power M)) (shell (power N)), f x := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => fpos x)
      intro x hx
      exact mem_Ico.mpr ⟨(mem_filter.mp hx).2.le, upper (mem_filter.mp hx).1⟩
    _ = ∑ n ∈ Ico (power M) (power N), d n := split_consecutive_sum shell sm f (pm hMN)
    _ = ∑ m ∈ Ico M N, ∑ n ∈ Ico (power m) (power (m+1)), d n :=
      split_consecutive_sum power pm d hMN
    _ ≤ ∑ m ∈ Ico M N, g m := sum_le_sum fun _ hm => block_bound (mem_Ico.mp hm).1
    _ ≤ ‖∑ m ∈ Ico M N, g m‖ := Real.le_norm_self _
    _ < ε := small _ apart

end OddPerfect.FiveThirds
