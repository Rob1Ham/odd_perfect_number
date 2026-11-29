module

public import OddPerfect.FiveThirdsFortySevenWindowData

/-!
# Checking the third-base windows for all bases above 1499

BRANCH_MAP: A1.
Closure: certify the indicated consecutive part of the 47,59 factor
table by independent kernel reductions on four windows at a time.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal.FortySevenFiftyNine

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 100000 in
theorem verified_last : (windows.drop 234).all windowPass = true := by
  change ((windows.drop 234).drop 0).all windowPass = true
  iterate 63
    apply joinChecks (k:=4)
    · decide +kernel
  decide +kernel

end OddPerfect.FiveThirds.EightTerminal.FortySevenFiftyNine
