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

private theorem rows0 : group 0 45 = true := by decide +kernel
private theorem rows45 : group 45 44 = true := by decide +kernel
private theorem rows89 : group 89 58 = true := by decide +kernel
private theorem rows147 : group 147 122 = true := by decide +kernel

/-- Transfer the verified terminal rows starting at offset 0. -/
theorem passA (tail : rest 269 = true) : rest 0 = true := by
  apply joinGroups (i:=0) (n:=45) rows0
  apply joinGroups (i:=45) (n:=44) rows45
  apply joinGroups (i:=89) (n:=58) rows89
  apply joinGroups (i:=147) (n:=122) rows147
  exact tail

end OddPerfect.FiveThirds.Length5Grid
