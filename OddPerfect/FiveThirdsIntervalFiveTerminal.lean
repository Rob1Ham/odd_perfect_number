module

public import OddPerfect.FiveThirdsIntervalFiveTables

/-!
# The final two free primes when the least is at least 59

BRANCH_MAP: A1.
Closure: Check all final intervals in independent groups of the verified table.
-/

public section
namespace OddPerfect.FiveThirds.IntervalCheck
set_option Elab.async false

@[expose] def fiveTerminal (s : Frame) : Bool :=
  automaticCheck (sparseChoices true) (fun xs => xs == exception) 2 s.1 (frameLower s) (frameUpper s) s.2.2.2

private theorem join_slices {s : List Frame} {p : Frame → Bool} {i k : ℕ}
    (ha : ((s.drop i).take k).all p = true) (hb : (s.drop (i+k)).all p = true) :
    (s.drop i).all p = true := by
  calc
    (s.drop i).all p = ((s.drop i).take k ++ (s.drop i).drop k).all p :=
      congrArg (fun ys : List Frame => ys.all p) (List.take_append_drop k (s.drop i)).symm
    _ = true := by simp only [List.all_append,List.drop_drop,ha,hb,Bool.true_and]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
theorem five_terminals : fiveStates.all fiveTerminal = true := by
  change (fiveStates.drop 0).all fiveTerminal = true
  apply join_slices (i:=0) (k:=21)
  · decide +kernel
  apply join_slices (i:=21) (k:=5)
  · decide +kernel
  apply join_slices (i:=26) (k:=42)
  · decide +kernel
  apply join_slices (i:=68) (k:=79)
  · decide +kernel
  apply join_slices (i:=147) (k:=20)
  · decide +kernel
  apply join_slices (i:=167) (k:=33)
  · decide +kernel
  apply join_slices (i:=200) (k:=63)
  · decide +kernel
  apply join_slices (i:=263) (k:=48)
  · decide +kernel
  apply join_slices (i:=311) (k:=5)
  · decide +kernel
  apply join_slices (i:=316) (k:=42)
  · decide +kernel
  apply join_slices (i:=358) (k:=83)
  · decide +kernel
  apply join_slices (i:=441) (k:=106)
  · decide +kernel
  decide +kernel

end OddPerfect.FiveThirds.IntervalCheck
