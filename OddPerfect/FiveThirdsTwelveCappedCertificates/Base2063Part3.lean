module

public import OddPerfect.FiveThirdsTwelveCappedCertificates.Base2063Part2

/-!
# Pages 36 through 36 of the full base-2063 index certificate

BRANCH_MAP: A1. The kernel checks each arithmetic page separately.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem checked36 : page2063_36.all (fastCheck 2063) = true := by decide +kernel

@[expose] def segment2063_3 :=
  [page2063_36]

theorem segment2063_3_checked : segment2063_3.all (fun pg => pg.all (fastCheck 2063)) = true := by
  simp only [segment2063_3, List.all_cons, List.all_nil, checked36, Bool.and_self]

end OddPerfect.FiveThirds.TwelveCapped
