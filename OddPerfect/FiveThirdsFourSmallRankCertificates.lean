module

public import OddPerfect.FiveThirdsFourSmallRankCheck

/-!
# Closed certificates for the four smallest free primes

BRANCH_MAP: A1. Closure: the full six-free-base run checks the common
bound on the product of its first four bases.
-/

public section
namespace OddPerfect.FiveThirds.FourSmallRank

set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

theorem six_checked : rankCheck 2 59100838626068693 2 1 5 startLower startUpper = true := by
  decide +kernel

theorem five_checked : rankCheck 1 39400559170775813 2 1 5 startLower startUpper = true := by
  decide +kernel

end OddPerfect.FiveThirds.FourSmallRank
