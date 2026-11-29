module

public import OddPerfect.FiveThirdsIntervalParameters
public import OddPerfect.FiveThirdsIntervalAutomatic
public meta import OddPerfect.FiveThirdsIntervalFrontier
public meta import OddPerfect.FiveThirdsIntervalParameters
import Mathlib.Tactic.Eval

/-!
# The first two free bases when all five are at least 59

BRANCH_MAP: A1.
Closure: Certify the 82 intermediate states after two free bases are chosen.
-/

public section
namespace OddPerfect.FiveThirds.IntervalCheck
set_option Elab.async false

@[expose] def fiveStart : List Frame := [frame 58 closedLower closedUpper []]

set_option maxRecDepth 80000 in
@[expose] def fiveIntermediate : List Frame := eval%
  frontier (sparseChoices true) 2 3 [frame 58 closedLower closedUpper []]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
theorem first_five_equality : frontier (sparseChoices true) 2 3 fiveStart = fiveIntermediate := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
theorem first_five_guards : frontierGuards (sparseChoices true) 2 3 fiveStart = true :=
  (automaticGuards_eq _ _ _ _).symm.trans (by decide +kernel)

end OddPerfect.FiveThirds.IntervalCheck
