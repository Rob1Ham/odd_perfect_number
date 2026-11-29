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

private theorem rows199 : group 199 4 = true := by decide +kernel
private theorem rows203 : group 203 22 = true := by decide +kernel
private theorem rows225 : group 225 91 = true := by decide +kernel
private theorem rows316 : rest 316 = true := by decide +kernel

/-- Transfer the verified rows starting at offset 199. -/
theorem passD : rest 199 = true := by
  apply joinGroups (i:=199) (n:=4) rows199
  apply joinGroups (i:=203) (n:=22) rows203
  apply joinGroups (i:=225) (n:=91) rows225
  exact rows316

end OddPerfect.FiveThirds.Length191Grid
