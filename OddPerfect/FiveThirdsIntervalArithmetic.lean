module

public import OddPerfect.FiveThirdsIntervalFrontier
public import OddPerfect.FiveThirdsIntervalAutomatic
public import OddPerfect.FiveThirdsIntervalParameters
public meta import OddPerfect.FiveThirdsIntervalFrontier
public meta import OddPerfect.FiveThirdsIntervalParameters
import Mathlib.Tactic.Eval

/-!
# Closed arithmetic for the four free primes

BRANCH_MAP: A1.
Closure: Check the integer comparisons for every candidate four-prime list.
-/

public section
namespace OddPerfect.FiveThirds
open SpoofBox IntervalCheck

-- Each intermediate tuple is checked against the exact recursive enumeration.
set_option Elab.async false

private def fourStart : List Frame := [frame 28 closedLower closedUpper []]
private def fourStates : List Frame := eval% frontier (sparseChoices false) 2 2 [frame 28 closedLower closedUpper []]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem four_equality : frontier (sparseChoices false) 2 2 fourStart = fourStates := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem four_guards : frontierGuards (sparseChoices false) 2 2 fourStart = true := by decide +kernel

private def fourTerminal (s : Frame) : Bool :=
  automaticCheck (sparseChoices false) (fun xs => xs == exception) 2 s.1 (frameLower s) (frameUpper s) s.2.2.2

/-- Recheck independent segments of the stored frontier with separate kernel reductions. -/
private theorem join_slices {s : List Frame} {p : Frame → Bool} {i k : ℕ}
    (ha : ((s.drop i).take k).all p = true) (hb : (s.drop (i+k)).all p = true) :
    (s.drop i).all p = true := by
  calc
    (s.drop i).all p = ((s.drop i).take k ++ (s.drop i).drop k).all p :=
      congrArg (fun ys : List Frame => ys.all p) (List.take_append_drop k (s.drop i)).symm
    _ = true := by simp only [List.all_append,List.drop_drop,ha,hb,Bool.true_and]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem four_terminals : fourStates.all fourTerminal = true := by
  change (fourStates.drop 0).all fourTerminal = true
  apply join_slices (i:=0) (k:=5)
  · decide +kernel
  apply join_slices (i:=5) (k:=14)
  · decide +kernel
  apply join_slices (i:=19) (k:=24)
  · decide +kernel
  apply join_slices (i:=43) (k:=6)
  · decide +kernel
  apply join_slices (i:=49) (k:=23)
  · decide +kernel
  apply join_slices (i:=72) (k:=14)
  · decide +kernel
  apply join_slices (i:=86) (k:=11)
  · decide +kernel
  apply join_slices (i:=97) (k:=39)
  · decide +kernel
  decide +kernel

private theorem run_frame (pick : ℕ → List (Ratio × Ratio)) (keep : List ℕ → Bool)
    (n p : ℕ) (lo hi : Ratio) (rev : List ℕ) :
    frameCheck pick keep n (frame p lo hi rev) = partialIndexCheck pick keep n p lo hi rev := rfl

set_option maxRecDepth 80000 in
theorem checked_sparse_four : sparseCheck false 4 28 = true := by
  have fe : fourTerminal = frameCheck (sparseChoices false) (fun xs => xs == exception) 2 := by
    funext s
    exact automaticCheck_eq _ _ 2 _ _ _ _
  have ht : fourStates.all (frameCheck (sparseChoices false) (fun xs => xs == exception) 2) := by
    rw [← fe]
    exact four_terminals
  have h := frontier_certificate four_guards four_equality ht
  have hh := List.all_eq_true.mp h (frame 28 closedLower closedUpper []) (by simp [fourStart])
  simpa only [sparseCheck,run_frame,Nat.reduceAdd] using hh

end OddPerfect.FiveThirds
