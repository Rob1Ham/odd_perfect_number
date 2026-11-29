module

public import OddPerfect.FiveThirdsGapRows

/-!
# The remaining fourth primes after the index-gap test

BRANCH_MAP: ROOT (five-thirds).
Closure: The complement of the certified gap survivors is impossible under the
ordered perfect-number hypotheses. A second test forces exponent four at x.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- Fourth-prime choices left after applying the gap with the universal floor at x. -/
@[expose] def gapSurvivors : Finset ℕ :=
  prefixCandidates.filter (fun u => gapRowCheckAt u 10 4 = false)

/-- Surviving fourth primes for which the gap alone has not forced exponent four at x. -/
@[expose] def gapHigherSurvivors : Finset ℕ :=
  gapSurvivors.filter (fun u => gapRowCheckAt u 10 6 = false)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem gapSurvivors_card : gapSurvivors.card = 181 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem gapHigherSurvivors_card : gapHigherSurvivors.card = 0 := by decide +kernel

end OddPerfect.FiveThirds
