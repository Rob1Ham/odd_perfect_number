module

public import OddPerfect.FiveThirdsTwelveCappedCertificates.Base47Part4

/-!
# Pages 0 through 17 of the full base-2063 index certificate

BRANCH_MAP: A1. The kernel checks each arithmetic page separately.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem checked0 : page2063_0.all (fastCheck 2063) = true := by decide +kernel
private theorem checked1 : page2063_1.all (fastCheck 2063) = true := by decide +kernel
private theorem checked2 : page2063_2.all (fastCheck 2063) = true := by decide +kernel
private theorem checked3 : page2063_3.all (fastCheck 2063) = true := by decide +kernel
private theorem checked4 : page2063_4.all (fastCheck 2063) = true := by decide +kernel
private theorem checked5 : page2063_5.all (fastCheck 2063) = true := by decide +kernel
private theorem checked6 : page2063_6.all (fastCheck 2063) = true := by decide +kernel
private theorem checked7 : page2063_7.all (fastCheck 2063) = true := by decide +kernel
private theorem checked8 : page2063_8.all (fastCheck 2063) = true := by decide +kernel
private theorem checked9 : page2063_9.all (fastCheck 2063) = true := by decide +kernel
private theorem checked10 : page2063_10.all (fastCheck 2063) = true := by decide +kernel
private theorem checked11 : page2063_11.all (fastCheck 2063) = true := by decide +kernel
private theorem checked12 : page2063_12.all (fastCheck 2063) = true := by decide +kernel
private theorem checked13 : page2063_13.all (fastCheck 2063) = true := by decide +kernel
private theorem checked14 : page2063_14.all (fastCheck 2063) = true := by decide +kernel
private theorem checked15 : page2063_15.all (fastCheck 2063) = true := by decide +kernel
private theorem checked16 : page2063_16.all (fastCheck 2063) = true := by decide +kernel
private theorem checked17 : page2063_17.all (fastCheck 2063) = true := by decide +kernel

@[expose] def segment2063_1 :=
  [page2063_0, page2063_1, page2063_2, page2063_3, page2063_4, page2063_5,
    page2063_6, page2063_7, page2063_8, page2063_9, page2063_10, page2063_11,
    page2063_12, page2063_13, page2063_14, page2063_15, page2063_16, page2063_17]

theorem segment2063_1_checked : segment2063_1.all (fun pg => pg.all (fastCheck 2063)) = true := by
  simp only [segment2063_1, List.all_cons, List.all_nil, checked0, checked1, checked2, checked3, checked4, checked5,
    checked6, checked7, checked8, checked9, checked10, checked11,
    checked12, checked13, checked14, checked15, checked16, checked17, Bool.and_self]

end OddPerfect.FiveThirds.TwelveCapped
