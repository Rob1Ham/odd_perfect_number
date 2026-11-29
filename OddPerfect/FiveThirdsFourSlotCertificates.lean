module

public import OddPerfect.FiveThirdsFourSlotTenRows
import Mathlib.Tactic.IntervalCases

/-!
# Closed certificates for the four remaining primes

BRANCH_MAP: A1.
Closure: Exclude three primes above 10^17 when at most eight divide the
cofactor, by checking all possible counts of remaining bases when the
exponent at 61 is at least ten.
-/

public section
namespace OddPerfect.FiveThirds.FourSlotCertificates
open FourSlotGrid FourSlotSearch

/-- Lower endpoint for a chosen exponent floor. The tail certificate uses ten. -/
@[expose] def startLower (e : ℕ) : ℕ := lowH 61 e

/-- Upper endpoint after reserving three primes above K. At the tail from
exponent ten onward, use the full geometric limit at 61. -/
@[expose] def startUpper (e : ℕ) : ℕ :=
  let u := if e < 10 then hiH 61 e else lim 61
  hiTimes (hiTimes (hiTimes u (lim K)) (lim K)) (lim K)

set_option maxRecDepth 80000
set_option maxHeartbeats 40000000

/-- A single initial interval covers all exponents at least ten on the
reserved base 61. Every count from zero through four passes the search. -/
theorem checkedTen {r : ℕ} (hr : r ≤ 4) :
    iCheck r 5 (startLower 10) (startUpper 10) = true := by
  rw [show startLower 10 = 1016666666666666666643302 by decide +kernel,
    show startUpper 10 = 1016666666666666697166671 by decide +kernel]
  by_cases h : r = 4
  · subst r
    exact FourSlotTenRows.checked
  · have h3 : r ≤ 3 := by omega
    clear hr h
    interval_cases r <;> decide +kernel

end OddPerfect.FiveThirds.FourSlotCertificates
