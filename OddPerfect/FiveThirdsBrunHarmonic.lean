module

public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reciprocal mass from prime-counting bounds on an interval

BRANCH_MAP: ROOT. Closure argument: Bound the eligible ordinary prime count
by a convergent reciprocal sieve, so every exact-five two-high candidate
intersects a fixed finite set of ordinary bases.
-/

public section
namespace OddPerfect.FiveThirds
open Finset Real MeasureTheory Filter
open scoped Interval

/-- Cumulative non-smoothed weight through the given real endpoint. -/
noncomputable def brunMass (w : ℕ → ℝ) (t : ℝ) : ℝ := ∑ n∈Icc 0 ⌊t⌋₊, w n

theorem brun_reciprocal_abel (w : ℕ → ℝ) {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    (∑ n∈Ioc ⌊a⌋₊ ⌊b⌋₊,(n:ℝ)⁻¹*w n) =
      b⁻¹*brunMass w b-a⁻¹*brunMass w a+
        ∫ t in a..b, (t^2)⁻¹*brunMass w t := by
  have nz (x : ℝ) (hx : x∈Set.Icc a b) : x≠0 := by linarith [hx.1]
  have cn : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc a b) := by
    exact (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (nz x hx))
  have sm := sum_mul_eq_sub_sub_integral_mul (f:=fun t : ℝ => t⁻¹) w (by linarith : 0≤a) hab
    (fun t ht => differentiableAt_inv (nz t ht)) (by simpa only [deriv_inv',Pi.neg_def] using cn.neg.integrableOn_Icc)
  rw [intervalIntegral.integral_of_le hab]
  simpa only [brunMass,deriv_inv,neg_mul,integral_neg,sub_neg_eq_add] using sm

/-- A two-sided interval estimate. The endpoint terms are retained exactly. -/
theorem brun_reciprocal_interval (w : ℕ → ℝ) {a b lo hi : ℝ} (ha : 1<a) (hab : a≤b)
    (count : ∀ t∈Set.Icc a b, lo*t/log t≤brunMass w t ∧ brunMass w t≤hi*t/log t) :
    let remainder := (∑ n∈Ioc ⌊a⌋₊ ⌊b⌋₊,(n:ℝ)⁻¹*w n)-(b⁻¹*brunMass w b-a⁻¹*brunMass w a)
    lo*(log (log b)-log (log a))≤remainder ∧ remainder≤hi*(log (log b)-log (log a)) := by
  dsimp only
  rw [brun_reciprocal_abel w ha hab,add_sub_cancel_left]
  have pos (t : ℝ) (ht : t∈Set.Icc a b) : 1<t := lt_of_lt_of_le ha ht.1
  have nz (t : ℝ) (ht : t∈Set.Icc a b) : t≠0 := by linarith [pos t ht]
  have invCont : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc a b) := by
    exact (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (nz x hx))
  have rc (C : ℝ) : ContinuousOn (fun t : ℝ => C*(t⁻¹/log t)) (Set.Icc a b) := by
    exact continuousOn_const.mul ((continuousOn_id.inv₀ nz).div (Real.continuousOn_log.mono (fun t ht => nz t ht)) (fun t ht => (Real.log_pos (pos t ht)).ne'))
  have isum : IntervalIntegrable (fun t => (t^2)⁻¹*brunMass w t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc w (by linarith : 0≤a) invCont.integrableOn_Icc)
  have ii (C : ℝ) : IntervalIntegrable (fun t : ℝ => C*(t⁻¹/log t)) volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (rc C).integrableOn_Icc
  have eval (C : ℝ) : (∫ t in a..b,C*(t⁻¹/log t))=C*(log (log b)-log (log a)) := by
    rw [intervalIntegral.integral_const_mul,integral_inv_div_log ha (ha.trans_le hab)]
  have rew (C t : ℝ) (ht : t∈Set.Icc a b) : C*(t⁻¹/log t)=(t^2)⁻¹*(C*t/log t) := by
    field_simp [nz t ht,(Real.log_pos (pos t ht)).ne']
  rw [←eval lo,←eval hi]
  constructor
  · apply intervalIntegral.integral_mono_on hab (ii lo) isum
    intro t ht
    rw [rew lo t ht]
    exact mul_le_mul_of_nonneg_left (count t ht).1 (by positivity)
  · apply intervalIntegral.integral_mono_on hab isum (ii hi)
    intro t ht
    rw [rew hi t ht]
    exact mul_le_mul_of_nonneg_left (count t ht).2 (by positivity)

/-- Sum of weighted reciprocals through a real endpoint. -/
noncomputable def brunHarmonic (w : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑n∈Icc 0 ⌊t⌋₊,(n:ℝ)⁻¹*w n

private theorem harmonic_diff (w : ℕ → ℝ) {a b : ℝ} (hab : a≤b) :
    (∑n∈Ioc ⌊a⌋₊ ⌊b⌋₊,(n:ℝ)⁻¹*w n)=brunHarmonic w b-brunHarmonic w a := by
  let A := Icc 0 ⌊a⌋₊
  let B := Ioc ⌊a⌋₊ ⌊b⌋₊
  have bound := Nat.floor_le_floor hab
  have union : A ∪ B = Icc 0 ⌊b⌋₊ := by
    ext n
    simp only [A,B,mem_union,mem_Icc,mem_Ioc,Nat.zero_le,true_and]
    omega
  have sep : Disjoint A B := disjoint_left.mpr (by
    intro x ha hb
    exact (not_lt_of_ge (mem_Icc.mp ha).2) (mem_Ioc.mp hb).1)
  unfold brunHarmonic
  rw [←union,sum_union sep]
  change _=_+_-_
  ring

/-- Eventual prime-count bounds give reciprocal bounds with the same two
coefficients, with fixed additive constants at the lower endpoint. -/
theorem brun_harmonic_from_counts (w : ℕ → ℝ) (npos : ∀ n,0≤w n) {lo hi : ℝ} (hhi : 0≤hi)
    (bounds : ∀ᶠ t : ℝ in atTop, lo*t/log t≤brunMass w t ∧ brunMass w t≤hi*t/log t) :
    ∃ c₁ c₂ : ℝ, ∀ᶠ t : ℝ in atTop,
      lo*log (log t)+c₁≤brunHarmonic w t ∧ brunHarmonic w t≤hi*log (log t)+c₂ := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp bounds
  let a := max T (Real.exp 1+2)
  have boundA : T≤a := le_max_left _ _
  have start : Real.exp 1+2≤a := le_max_right _ _
  have ha : 1<a := by linarith [Real.exp_pos (1:ℝ)]
  let baseTerm := brunHarmonic w a-a⁻¹*brunMass w a
  refine ⟨baseTerm-lo*log (log a),baseTerm+hi-hi*log (log a),eventually_atTop.mpr ⟨a,?_⟩⟩
  intro t ht
  have interval := brun_reciprocal_interval w ha ht (fun x hx => hT x (boundA.trans hx.1))
  dsimp only at interval
  rw [harmonic_diff w ht] at interval
  have pos : 0<t := by linarith
  have log1 : 1≤log t := (Real.le_log_iff_exp_le pos).mpr (by linarith)
  have ub := (hT t (boundA.trans ht)).2.trans (div_le_self (mul_nonneg hhi pos.le) log1)
  have mass : 0≤brunMass w t := sum_nonneg fun n _ => npos n
  have endLo : 0≤t⁻¹*brunMass w t := mul_nonneg (inv_nonneg.mpr pos.le) mass
  have endHi : t⁻¹*brunMass w t≤hi := by
    rw [←div_eq_inv_mul,div_le_iff₀ pos]
    exact ub
  dsimp only [baseTerm]
  constructor <;> linarith [interval.1, interval.2]

end OddPerfect.FiveThirds
