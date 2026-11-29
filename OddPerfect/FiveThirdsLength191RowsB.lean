module

public import OddPerfect.FiveThirdsLength191Prefix
import all OddPerfect.FiveThirdsLength191Prefix

/-!
# Length-191 terminal intervals

BRANCH_MAP: A1.
Closure: Check the two remaining prime bases for a consecutive group of
the forced length-191 support intervals.
-/
public section
namespace OddPerfect.FiveThirds.Length191Grid

set_option maxRecDepth 80000
set_option maxHeartbeats 40000000

private theorem rows67 : group 67 4 = true := by decide +kernel
private theorem rows71 : group 71 22 = true := by decide +kernel
private theorem rows93 : group 93 41 = true := by decide +kernel

/-- Transfer the verified rows starting at offset 67. -/
theorem passB (tail : rest 134 = true) : rest 67 = true := by
  apply joinGroups (i:=67) (n:=4) rows67
  apply joinGroups (i:=71) (n:=22) rows71
  apply joinGroups (i:=93) (n:=41) rows93
  exact tail

end OddPerfect.FiveThirds.Length191Grid
