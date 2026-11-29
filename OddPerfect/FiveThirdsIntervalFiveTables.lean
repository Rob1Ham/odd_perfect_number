module

public import OddPerfect.FiveThirdsIntervalFiveFirst
public meta import OddPerfect.FiveThirdsIntervalFiveFirst
public meta import OddPerfect.FiveThirdsIntervalFrontier
public meta import OddPerfect.FiveThirdsIntervalParameters
import Mathlib.Tactic.Eval

/-!
# The third free base when the least is at least 59

BRANCH_MAP: A1.
Closure: Certify all 608 two-slot subproblems using the preceding 82 states.
-/

public section
namespace OddPerfect.FiveThirds.IntervalCheck
set_option Elab.async false

set_option maxRecDepth 80000 in
@[expose] def fiveRows : List (Frame × List Frame) := eval%
  fiveIntermediate.map (fun s => (s,nextFrames (sparseChoices true) 3 s))

@[expose] def fiveStates : List Frame := fiveRows.flatMap Prod.snd

set_option maxRecDepth 80000 in
private theorem row_keys : fiveRows.map Prod.fst = fiveIntermediate := by
  apply beq_iff_eq.mp
  decide +kernel

private def rowMatches (r : Frame × List Frame) := nextFrames (sparseChoices true) 3 r.1 == r.2

private theorem match_yields (rs : List (Frame × List Frame)) (h : rs.all rowMatches) :
    (rs.map Prod.fst).flatMap (nextFrames (sparseChoices true) 3) = rs.flatMap Prod.snd := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hR : nextFrames (sparseChoices true) 3 r.1 = r.2 :=
      beq_iff_eq.mp (List.all_eq_true.mp h r (by simp) : rowMatches r = true)
    have hT : rs.all rowMatches := List.all_eq_true.mpr
      (fun x hx => List.all_eq_true.mp h x (List.mem_cons_of_mem r hx))
    simp only [List.map_cons,List.flatMap_cons,hR,ih hT]

private theorem join_rows {s : List (Frame × List Frame)} {p : (Frame × List Frame) → Bool} {i k : ℕ}
    (ha : ((s.drop i).take k).all p = true) (hb : (s.drop (i+k)).all p = true) :
    (s.drop i).all p = true := by
  calc
    (s.drop i).all p = ((s.drop i).take k ++ (s.drop i).drop k).all p :=
      congrArg (fun ys : List (Frame × List Frame) => ys.all p) (List.take_append_drop k (s.drop i)).symm
    _ = true := by simp only [List.all_append,List.drop_drop,ha,hb,Bool.true_and]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem rows_match : fiveRows.all rowMatches = true := by
  change (fiveRows.drop 0).all rowMatches = true
  apply join_rows (i:=0) (k:=10)
  · decide +kernel
  apply join_rows (i:=10) (k:=10)
  · decide +kernel
  apply join_rows (i:=20) (k:=10)
  · decide +kernel
  apply join_rows (i:=30) (k:=10)
  · decide +kernel
  apply join_rows (i:=40) (k:=10)
  · decide +kernel
  apply join_rows (i:=50) (k:=10)
  · decide +kernel
  apply join_rows (i:=60) (k:=10)
  · decide +kernel
  apply join_rows (i:=70) (k:=10)
  · decide +kernel
  decide +kernel

theorem five_equality : frontier (sparseChoices true) 1 2 fiveIntermediate = fiveStates := by
  change fiveIntermediate.flatMap (nextFrames (sparseChoices true) 3) = fiveRows.flatMap Prod.snd
  rw [← row_keys]
  exact match_yields _ rows_match

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
theorem five_guards : frontierGuards (sparseChoices true) 1 2 fiveIntermediate = true :=
  (automaticGuards_eq _ _ _ _).symm.trans (by decide +kernel)

end OddPerfect.FiveThirds.IntervalCheck
