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

private theorem rows134 : group 134 8 = true := by decide +kernel
private theorem rows142 : group 142 57 = true := by decide +kernel

/-- Transfer the verified rows starting at offset 134. -/
theorem passC (tail : rest 199 = true) : rest 134 = true := by
  apply joinGroups (i:=134) (n:=8) rows134
  apply joinGroups (i:=142) (n:=57) rows142
  exact tail

end OddPerfect.FiveThirds.Length191Grid
