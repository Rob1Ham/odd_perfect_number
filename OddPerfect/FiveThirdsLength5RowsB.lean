module

public import OddPerfect.FiveThirdsLength5Prefix
import all OddPerfect.FiveThirdsLength5Prefix

/-!
# Length-191 terminal intervals

BRANCH_MAP: A1.
Closure: Check the two remaining prime bases for a consecutive group of
the forced length-five support intervals.
-/
public section
namespace OddPerfect.FiveThirds.Length5Grid

set_option maxRecDepth 80000
set_option maxHeartbeats 40000000

private theorem rows269 : group 269 44 = true := by decide +kernel
private theorem rows313 : group 313 44 = true := by decide +kernel
private theorem rows357 : rest 357 = true := by decide +kernel

/-- Transfer the verified terminal rows starting at offset 269. -/
theorem passB : rest 269 = true := by
  apply joinGroups (i:=269) (n:=44) rows269
  apply joinGroups (i:=313) (n:=44) rows313
  exact rows357

end OddPerfect.FiveThirds.Length5Grid
