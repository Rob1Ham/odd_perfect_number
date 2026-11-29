module

public import OddPerfect.FiveThirdsTwelveCappedCertificates.Base2063Part3

/-!
# Pages 0 through 17 of the full base-3329 index certificate

BRANCH_MAP: A1. The kernel checks each arithmetic page separately.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem checked0 : page3329_0.all (fastCheck 3329) = true := by decide +kernel
private theorem checked1 : page3329_1.all (fastCheck 3329) = true := by decide +kernel
private theorem checked2 : page3329_2.all (fastCheck 3329) = true := by decide +kernel
private theorem checked3 : page3329_3.all (fastCheck 3329) = true := by decide +kernel
private theorem checked4 : page3329_4.all (fastCheck 3329) = true := by decide +kernel
private theorem checked5 : page3329_5.all (fastCheck 3329) = true := by decide +kernel
private theorem checked6 : page3329_6.all (fastCheck 3329) = true := by decide +kernel
private theorem checked7 : page3329_7.all (fastCheck 3329) = true := by decide +kernel
private theorem checked8 : page3329_8.all (fastCheck 3329) = true := by decide +kernel
private theorem checked9 : page3329_9.all (fastCheck 3329) = true := by decide +kernel
private theorem checked10 : page3329_10.all (fastCheck 3329) = true := by decide +kernel
private theorem checked11 : page3329_11.all (fastCheck 3329) = true := by decide +kernel
private theorem checked12 : page3329_12.all (fastCheck 3329) = true := by decide +kernel
private theorem checked13 : page3329_13.all (fastCheck 3329) = true := by decide +kernel
private theorem checked14 : page3329_14.all (fastCheck 3329) = true := by decide +kernel
private theorem checked15 : page3329_15.all (fastCheck 3329) = true := by decide +kernel
private theorem checked16 : page3329_16.all (fastCheck 3329) = true := by decide +kernel
private theorem checked17 : page3329_17.all (fastCheck 3329) = true := by decide +kernel

@[expose] def segment3329_1 :=
  [page3329_0, page3329_1, page3329_2, page3329_3, page3329_4, page3329_5,
    page3329_6, page3329_7, page3329_8, page3329_9, page3329_10, page3329_11,
    page3329_12, page3329_13, page3329_14, page3329_15, page3329_16, page3329_17]

theorem segment3329_1_checked : segment3329_1.all (fun pg => pg.all (fastCheck 3329)) = true := by
  simp only [segment3329_1, List.all_cons, List.all_nil, checked0, checked1, checked2, checked3, checked4, checked5,
    checked6, checked7, checked8, checked9, checked10, checked11,
    checked12, checked13, checked14, checked15, checked16, checked17, Bool.and_self]

end OddPerfect.FiveThirds.TwelveCapped
