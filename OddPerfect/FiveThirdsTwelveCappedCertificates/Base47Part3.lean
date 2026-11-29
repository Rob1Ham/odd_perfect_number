module

public import OddPerfect.FiveThirdsTwelveCappedCertificates.Base47Part2

/-!
# Pages 36 through 53 of the full base-47 index certificate

BRANCH_MAP: A1. The kernel checks each arithmetic page separately.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem checked36 : page47_36.all (fastCheck 47) = true := by decide +kernel
private theorem checked37 : page47_37.all (fastCheck 47) = true := by decide +kernel
private theorem checked38 : page47_38.all (fastCheck 47) = true := by decide +kernel
private theorem checked39 : page47_39.all (fastCheck 47) = true := by decide +kernel
private theorem checked40 : page47_40.all (fastCheck 47) = true := by decide +kernel
private theorem checked41 : page47_41.all (fastCheck 47) = true := by decide +kernel
private theorem checked42 : page47_42.all (fastCheck 47) = true := by decide +kernel
private theorem checked43 : page47_43.all (fastCheck 47) = true := by decide +kernel
private theorem checked44 : page47_44.all (fastCheck 47) = true := by decide +kernel
private theorem checked45 : page47_45.all (fastCheck 47) = true := by decide +kernel
private theorem checked46 : page47_46.all (fastCheck 47) = true := by decide +kernel
private theorem checked47 : page47_47.all (fastCheck 47) = true := by decide +kernel
private theorem checked48 : page47_48.all (fastCheck 47) = true := by decide +kernel
private theorem checked49 : page47_49.all (fastCheck 47) = true := by decide +kernel
private theorem checked50 : page47_50.all (fastCheck 47) = true := by decide +kernel
private theorem checked51 : page47_51.all (fastCheck 47) = true := by decide +kernel
private theorem checked52 : page47_52.all (fastCheck 47) = true := by decide +kernel
private theorem checked53 : page47_53.all (fastCheck 47) = true := by decide +kernel

@[expose] def segment47_3 :=
  [page47_36, page47_37, page47_38, page47_39, page47_40, page47_41,
    page47_42, page47_43, page47_44, page47_45, page47_46, page47_47,
    page47_48, page47_49, page47_50, page47_51, page47_52, page47_53]

theorem segment47_3_checked : segment47_3.all (fun pg => pg.all (fastCheck 47)) = true := by
  simp only [segment47_3, List.all_cons, List.all_nil, checked36, checked37, checked38, checked39, checked40, checked41,
    checked42, checked43, checked44, checked45, checked46, checked47,
    checked48, checked49, checked50, checked51, checked52, checked53, Bool.and_self]

end OddPerfect.FiveThirds.TwelveCapped
