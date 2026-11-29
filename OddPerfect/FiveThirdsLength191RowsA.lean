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

private theorem rows0 : group 0 3 = true := by decide +kernel
private theorem rows3 : group 3 11 = true := by decide +kernel
private theorem rows14 : group 14 53 = true := by decide +kernel

/-- Transfer the verified rows starting at offset 0. -/
theorem passA (tail : rest 67 = true) : rest 0 = true := by
  apply joinGroups (i:=0) (n:=3) rows0
  apply joinGroups (i:=3) (n:=11) rows3
  apply joinGroups (i:=14) (n:=53) rows14
  exact tail

end OddPerfect.FiveThirds.Length191Grid
