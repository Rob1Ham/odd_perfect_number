module

public import OddPerfect.FiveThirdsTwelveCappedChecks

/-!
# Pages 0 through 17 of the full base-47 index certificate

BRANCH_MAP: A1. The kernel checks each arithmetic page separately.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem checked0 : page47_0.all (fastCheck 47) = true := by decide +kernel
private theorem checked1 : page47_1.all (fastCheck 47) = true := by decide +kernel
private theorem checked2 : page47_2.all (fastCheck 47) = true := by decide +kernel
private theorem checked3 : page47_3.all (fastCheck 47) = true := by decide +kernel
private theorem checked4 : page47_4.all (fastCheck 47) = true := by decide +kernel
private theorem checked5 : page47_5.all (fastCheck 47) = true := by decide +kernel
private theorem checked6 : page47_6.all (fastCheck 47) = true := by decide +kernel
private theorem checked7 : page47_7.all (fastCheck 47) = true := by decide +kernel
private theorem checked8 : page47_8.all (fastCheck 47) = true := by decide +kernel
private theorem checked9 : page47_9.all (fastCheck 47) = true := by decide +kernel
private theorem checked10 : page47_10.all (fastCheck 47) = true := by decide +kernel
private theorem checked11 : page47_11.all (fastCheck 47) = true := by decide +kernel
private theorem checked12 : page47_12.all (fastCheck 47) = true := by decide +kernel
private theorem checked13 : page47_13.all (fastCheck 47) = true := by decide +kernel
private theorem checked14 : page47_14.all (fastCheck 47) = true := by decide +kernel
private theorem checked15 : page47_15.all (fastCheck 47) = true := by decide +kernel
private theorem checked16 : page47_16.all (fastCheck 47) = true := by decide +kernel
private theorem checked17 : page47_17.all (fastCheck 47) = true := by decide +kernel

@[expose] def segment47_1 :=
  [page47_0, page47_1, page47_2, page47_3, page47_4, page47_5,
    page47_6, page47_7, page47_8, page47_9, page47_10, page47_11,
    page47_12, page47_13, page47_14, page47_15, page47_16, page47_17]

theorem segment47_1_checked : segment47_1.all (fun pg => pg.all (fastCheck 47)) = true := by
  simp only [segment47_1, List.all_cons, List.all_nil, checked0, checked1, checked2, checked3, checked4, checked5,
    checked6, checked7, checked8, checked9, checked10, checked11,
    checked12, checked13, checked14, checked15, checked16, checked17, Bool.and_self]

end OddPerfect.FiveThirds.TwelveCapped
