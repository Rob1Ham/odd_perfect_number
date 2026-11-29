module

public import OddPerfect.FiveThirdsTwelveCappedCertificates.Base47Part3

/-!
# Pages 54 through 71 of the full base-47 index certificate

BRANCH_MAP: A1. The kernel checks each arithmetic page separately.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem checked54 : page47_54.all (fastCheck 47) = true := by decide +kernel
private theorem checked55 : page47_55.all (fastCheck 47) = true := by decide +kernel
private theorem checked56 : page47_56.all (fastCheck 47) = true := by decide +kernel
private theorem checked57 : page47_57.all (fastCheck 47) = true := by decide +kernel
private theorem checked58 : page47_58.all (fastCheck 47) = true := by decide +kernel
private theorem checked59 : page47_59.all (fastCheck 47) = true := by decide +kernel
private theorem checked60 : page47_60.all (fastCheck 47) = true := by decide +kernel
private theorem checked61 : page47_61.all (fastCheck 47) = true := by decide +kernel
private theorem checked62 : page47_62.all (fastCheck 47) = true := by decide +kernel
private theorem checked63 : page47_63.all (fastCheck 47) = true := by decide +kernel
private theorem checked64 : page47_64.all (fastCheck 47) = true := by decide +kernel
private theorem checked65 : page47_65.all (fastCheck 47) = true := by decide +kernel
private theorem checked66 : page47_66.all (fastCheck 47) = true := by decide +kernel
private theorem checked67 : page47_67.all (fastCheck 47) = true := by decide +kernel
private theorem checked68 : page47_68.all (fastCheck 47) = true := by decide +kernel
private theorem checked69 : page47_69.all (fastCheck 47) = true := by decide +kernel
private theorem checked70 : page47_70.all (fastCheck 47) = true := by decide +kernel
private theorem checked71 : page47_71.all (fastCheck 47) = true := by decide +kernel

@[expose] def segment47_4 :=
  [page47_54, page47_55, page47_56, page47_57, page47_58, page47_59,
    page47_60, page47_61, page47_62, page47_63, page47_64, page47_65,
    page47_66, page47_67, page47_68, page47_69, page47_70, page47_71]

theorem segment47_4_checked : segment47_4.all (fun pg => pg.all (fastCheck 47)) = true := by
  simp only [segment47_4, List.all_cons, List.all_nil, checked54, checked55, checked56, checked57, checked58, checked59,
    checked60, checked61, checked62, checked63, checked64, checked65,
    checked66, checked67, checked68, checked69, checked70, checked71, Bool.and_self]

end OddPerfect.FiveThirds.TwelveCapped
