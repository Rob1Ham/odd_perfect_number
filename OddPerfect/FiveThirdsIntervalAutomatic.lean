module

public import OddPerfect.FiveThirdsIntervalFrontier
public import OddPerfect.FiveThirdsIntervalLast
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Tactic.Ring

/-!
# Automatic cutoffs in a finite abundancy search

BRANCH_MAP: A1.
Closure: prove both rational boundary checks from the integer division
formulas and avoid recomputing them at every prefix.
-/

public section
namespace OddPerfect.FiveThirds.IntervalCheck
open SpoofBox

private theorem adjacent_pow (c k : ℕ) :
    (c+1)^(k+1) ≤ c^(k+1)+(k+1)*(c+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := Nat.mul_le_mul_right ((k+1)*(c+1)^k) (Nat.le_succ c)
    calc
      (c+1)^(k+1+1) = c*(c+1)^(k+1)+(c+1)^(k+1) := by ring
      _ ≤ c*(c^(k+1)+(k+1)*(c+1)^k)+(c+1)^(k+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left c ih) _
      _ = c^(k+1+1) + c*((k+1)*(c+1)^k) + (c+1)^(k+1) := by ring
      _ ≤ c^(k+1+1) + (c+1)*((k+1)*(c+1)^k) + (c+1)^(k+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left hh _) _
      _ = _ := by ring

theorem upper_cutoff {hi : Ratio} (h : hi.num < hi.den) (k : ℕ) :
    let cap := max 2 ((k+1)*hi.den/(hi.den-hi.num))
    below (mulR hi (powR (up (cap+1)) (k+1))) = true := by
  let c := max 2 ((k+1)*hi.den/(hi.den-hi.num))
  change decide (hi.num*(c+1)^(k+1) ≤ hi.den*(c+1-1)^(k+1)) = true
  apply decide_eq_true
  rw [Nat.add_sub_cancel]
  have hd : 0<hi.den-hi.num := by omega
  have H := Nat.lt_mul_div_succ ((k+1)*hi.den) hd
  have hc : (k+1)*hi.den ≤ (hi.den-hi.num)*(c+1) := by
    apply H.le.trans
    apply Nat.mul_le_mul_left
    exact Nat.succ_le_succ (le_max_right _ _)
  have step : hi.den*((k+1)*(c+1)^k) ≤ (hi.den-hi.num)*(c+1)^(k+1) := by
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul_right ((c+1)^k) hc
  have base := Nat.mul_le_mul_left hi.den (adjacent_pow c k)
  rw [Nat.mul_add] at base
  have hsum : (hi.den-hi.num)*(c+1)^(k+1)+hi.num*(c+1)^(k+1)=hi.den*(c+1)^(k+1) := by
    rw [← Nat.add_mul,Nat.sub_add_cancel h.le]
  omega

private theorem lower_cutoff {lo : Ratio} (h : lo.num<lo.den) :
    let l := lo.num/(lo.den-lo.num)
    above (mulR lo (finite l 1)) = true := by
  let t := lo.num/(lo.den-lo.num)
  change decide (lo.den*((t-1)*t^1) ≤ lo.num*(t^2-1)) = true
  apply decide_eq_true
  have hd : (lo.den-lo.num)*t ≤ lo.num := Nat.mul_div_le _ _
  have b : lo.den*t ≤ lo.num*(t+1) := by
    rw [← Nat.sub_add_cancel h.le,Nat.add_mul,Nat.mul_add]
    omega
  simpa only [pow_one,pow_two,mul_self_tsub_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    using Nat.mul_le_mul_right (t-1) b

/-- The floor and ceiling guard inequalities follow from the division algorithm
and the difference of two adjacent powers. Only the test for a finite ceiling
is needed to certify them. -/
theorem stepGuard_auto (k : ℕ) (s : Frame) :
    stepGuard (k+1) s = (above (frameLower s) || !above (frameUpper s)) := by
  by_cases hl : above (frameLower s)
  · simp [stepGuard,hl]
  by_cases hh : above (frameUpper s)
  · simp [stepGuard,hl,hh]
  have l := lower_cutoff (show (frameLower s).num < (frameLower s).den by simpa [above] using hl)
  have u := upper_cutoff (show (frameUpper s).num < (frameUpper s).den by simpa [above] using hh) k
  simp [stepGuard,hl,hh,l,u]

/-- Perform the same search without recomputing the automatic ratio guards. -/
@[expose] def automaticCheck (pick : ℕ → List (Ratio × Ratio)) (keep : List ℕ → Bool) :
    ℕ → ℕ → Ratio → Ratio → List ℕ → Bool
  | 0, _, lo, hi, rev => above lo || below hi || keep rev.reverse
  | k+1, last, lo, hi, rev =>
    if above lo then true else if above hi then false else
    let l := lo.num/(lo.den-lo.num)
    let cap := max 2 ((k+1)*hi.den/(hi.den-hi.num))
    let floor := max l last
    if k=0 ∧ cap<6*((floor+1)/6)+5 then true else
    (candidates floor cap).all fun p =>
      (pick p).all fun z => automaticCheck pick keep k p (mulR lo z.1) (mulR hi z.2) (p::rev)

theorem automaticCheck_eq (pick : ℕ → List (Ratio × Ratio)) (keep : List ℕ → Bool)
    (k last : ℕ) (lo hi : Ratio) (rev : List ℕ) :
    automaticCheck pick keep k last lo hi rev = partialIndexCheck pick keep k last lo hi rev := by
  rw [← lastSlotCheck_eq]
  induction k generalizing last lo hi rev with
  | zero => rfl
  | succ k ih =>
    rw [automaticCheck,lastSlotCheck]
    by_cases hl : above lo
    · simp only [hl,↓reduceIte]
    by_cases hh : above hi
    · simp only [hl,hh,Bool.false_eq_true,↓reduceIte]
    have l := lower_cutoff (show lo.num<lo.den by simpa [above] using hl)
    have u := upper_cutoff (show hi.num<hi.den by simpa [above] using hh) k
    simp only [hl,hh,Bool.false_eq_true,↓reduceIte,l,u,ih,Bool.or_true,Bool.true_and]

/-- Check only that each upper partial product remains strictly below one
until the next base has been chosen. -/
@[expose] def automaticGuards (pick : ℕ → List (Ratio × Ratio)) :
    ℕ → ℕ → List Frame → Bool
  | 0,_,_ => true
  | d+1,n,ss =>
    ss.all (fun s => above (frameLower s) || !above (frameUpper s)) &&
      automaticGuards pick d n (ss.flatMap (nextFrames pick (d+n+1)))

theorem automaticGuards_eq (pick : ℕ → List (Ratio × Ratio)) (d n : ℕ) (ss : List Frame) :
    automaticGuards pick d n ss = frontierGuards pick d n ss := by
  induction d generalizing ss with
  | zero => rfl
  | succ d ih =>
    simp only [automaticGuards,frontierGuards,ih,funext (stepGuard_auto (d+n))]

end OddPerfect.FiveThirds.IntervalCheck
