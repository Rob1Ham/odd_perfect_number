module

public import OddPerfect.FiveThirdsTwelveCappedCertificates.Base47Part1

/-!
# Pages 18 through 35 of the full base-47 index certificate

BRANCH_MAP: A1. The kernel checks each arithmetic page separately.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem checked18 : page47_18.all (fastCheck 47) = true := by decide +kernel
private theorem checked19 : page47_19.all (fastCheck 47) = true := by decide +kernel
private theorem checked20 : page47_20.all (fastCheck 47) = true := by decide +kernel
private theorem checked21 : page47_21.all (fastCheck 47) = true := by decide +kernel
private theorem checked22 : page47_22.all (fastCheck 47) = true := by decide +kernel
private theorem checked23 : page47_23.all (fastCheck 47) = true := by decide +kernel
private theorem checked24 : page47_24.all (fastCheck 47) = true := by decide +kernel
private theorem checked25 : page47_25.all (fastCheck 47) = true := by decide +kernel
private theorem checked26 : page47_26.all (fastCheck 47) = true := by decide +kernel
private theorem checked27 : page47_27.all (fastCheck 47) = true := by decide +kernel
private theorem checked28 : page47_28.all (fastCheck 47) = true := by decide +kernel
private theorem checked29 : page47_29.all (fastCheck 47) = true := by decide +kernel
private theorem checked30 : page47_30.all (fastCheck 47) = true := by decide +kernel
private theorem checked31 : page47_31.all (fastCheck 47) = true := by decide +kernel
private theorem checked32 : page47_32.all (fastCheck 47) = true := by decide +kernel
private theorem checked33 : page47_33.all (fastCheck 47) = true := by decide +kernel
private theorem checked34 : page47_34.all (fastCheck 47) = true := by decide +kernel
private theorem checked35 : page47_35.all (fastCheck 47) = true := by decide +kernel

@[expose] def segment47_2 :=
  [page47_18, page47_19, page47_20, page47_21, page47_22, page47_23,
    page47_24, page47_25, page47_26, page47_27, page47_28, page47_29,
    page47_30, page47_31, page47_32, page47_33, page47_34, page47_35]

theorem segment47_2_checked : segment47_2.all (fun pg => pg.all (fastCheck 47)) = true := by
  simp only [segment47_2, List.all_cons, List.all_nil, checked18, checked19, checked20, checked21, checked22, checked23,
    checked24, checked25, checked26, checked27, checked28, checked29,
    checked30, checked31, checked32, checked33, checked34, checked35, Bool.and_self]

end OddPerfect.FiveThirds.TwelveCapped
