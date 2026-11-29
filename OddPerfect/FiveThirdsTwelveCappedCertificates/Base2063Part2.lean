module

public import OddPerfect.FiveThirdsTwelveCappedCertificates.Base2063Part1

public import OddPerfect.FiveThirdsTwelveCappedCertificates.SharedPrimes

/-!
# Pages 18 through 35 of the full base-2063 index certificate

BRANCH_MAP: A1. The kernel checks each arithmetic page separately.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem checked18 : page2063_18.all (fastCheck 2063) = true := by decide +kernel
private theorem checked19 : page2063_19.all (fastCheck 2063) = true := by decide +kernel
private theorem checked20 : page2063_20.all (fastCheck 2063) = true := by
  exact shared_page (n := 10567) shared_prime_10567 (by decide) (by decide +kernel) (by decide +kernel)
private theorem checked21 : page2063_21.all (fastCheck 2063) = true := by decide +kernel
private theorem checked22 : page2063_22.all (fastCheck 2063) = true := by decide +kernel
private theorem checked23 : page2063_23.all (fastCheck 2063) = true := by decide +kernel
private theorem checked24 : page2063_24.all (fastCheck 2063) = true := by
  exact shared_page (n := 12763) shared_prime_12763 (by decide) (by decide +kernel) (by decide +kernel)
private theorem checked25 : page2063_25.all (fastCheck 2063) = true := by decide +kernel
private theorem checked26 : page2063_26.all (fastCheck 2063) = true := by decide +kernel
private theorem checked27 : page2063_27.all (fastCheck 2063) = true := by decide +kernel
private theorem checked28 : page2063_28.all (fastCheck 2063) = true := by decide +kernel
private theorem checked29 : page2063_29.all (fastCheck 2063) = true := by decide +kernel
private theorem checked30 : page2063_30.all (fastCheck 2063) = true := by decide +kernel
private theorem checked31 : page2063_31.all (fastCheck 2063) = true := by decide +kernel
private theorem checked32 : page2063_32.all (fastCheck 2063) = true := by decide +kernel
private theorem checked33 : page2063_33.all (fastCheck 2063) = true := by decide +kernel
private theorem checked34 : page2063_34.all (fastCheck 2063) = true := by decide +kernel
private theorem checked35 : page2063_35.all (fastCheck 2063) = true := by decide +kernel

@[expose] def segment2063_2 :=
  [page2063_18, page2063_19, page2063_20, page2063_21, page2063_22, page2063_23,
    page2063_24, page2063_25, page2063_26, page2063_27, page2063_28, page2063_29,
    page2063_30, page2063_31, page2063_32, page2063_33, page2063_34, page2063_35]

theorem segment2063_2_checked : segment2063_2.all (fun pg => pg.all (fastCheck 2063)) = true := by
  simp only [segment2063_2, List.all_cons, List.all_nil, checked18, checked19, checked20, checked21, checked22, checked23,
    checked24, checked25, checked26, checked27, checked28, checked29,
    checked30, checked31, checked32, checked33, checked34, checked35, Bool.and_self]

end OddPerfect.FiveThirds.TwelveCapped
