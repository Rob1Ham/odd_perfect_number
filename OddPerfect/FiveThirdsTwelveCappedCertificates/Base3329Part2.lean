module

public import OddPerfect.FiveThirdsTwelveCappedCertificates.Base3329Part1

public import OddPerfect.FiveThirdsTwelveCappedCertificates.SharedPrimes

/-!
# Pages 18 through 34 of the full base-3329 index certificate

BRANCH_MAP: A1. The kernel checks each arithmetic page separately.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem checked18 : page3329_18.all (fastCheck 3329) = true := by decide +kernel
private theorem checked19 : page3329_19.all (fastCheck 3329) = true := by decide +kernel
private theorem checked20 : page3329_20.all (fastCheck 3329) = true := by
  exact shared_page (n := 10567) shared_prime_10567 (by decide) (by decide +kernel) (by decide +kernel)
private theorem checked21 : page3329_21.all (fastCheck 3329) = true := by decide +kernel
private theorem checked22 : page3329_22.all (fastCheck 3329) = true := by decide +kernel
private theorem checked23 : page3329_23.all (fastCheck 3329) = true := by decide +kernel
private theorem checked24 : page3329_24.all (fastCheck 3329) = true := by
  exact shared_page (n := 12763) shared_prime_12763 (by decide) (by decide +kernel) (by decide +kernel)
private theorem checked25 : page3329_25.all (fastCheck 3329) = true := by decide +kernel
private theorem checked26 : page3329_26.all (fastCheck 3329) = true := by decide +kernel
private theorem checked27 : page3329_27.all (fastCheck 3329) = true := by decide +kernel
private theorem checked28 : page3329_28.all (fastCheck 3329) = true := by decide +kernel
private theorem checked29 : page3329_29.all (fastCheck 3329) = true := by decide +kernel
private theorem checked30 : page3329_30.all (fastCheck 3329) = true := by decide +kernel
private theorem checked31 : page3329_31.all (fastCheck 3329) = true := by decide +kernel
private theorem checked32 : page3329_32.all (fastCheck 3329) = true := by decide +kernel
private theorem checked33 : page3329_33.all (fastCheck 3329) = true := by decide +kernel
private theorem checked34 : page3329_34.all (fastCheck 3329) = true := by decide +kernel

@[expose] def segment3329_2 :=
  [page3329_18, page3329_19, page3329_20, page3329_21, page3329_22, page3329_23,
    page3329_24, page3329_25, page3329_26, page3329_27, page3329_28, page3329_29,
    page3329_30, page3329_31, page3329_32, page3329_33, page3329_34]

theorem segment3329_2_checked : segment3329_2.all (fun pg => pg.all (fastCheck 3329)) = true := by
  simp only [segment3329_2, List.all_cons, List.all_nil, checked18, checked19, checked20, checked21, checked22, checked23,
    checked24, checked25, checked26, checked27, checked28, checked29,
    checked30, checked31, checked32, checked33, checked34, Bool.and_self]

end OddPerfect.FiveThirds.TwelveCapped
