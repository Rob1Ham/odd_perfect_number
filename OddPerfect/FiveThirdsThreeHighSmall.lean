module

public import OddPerfect.SpoofBoxes
public import OddPerfect.FiveThirdsSmallRowCover

/-!
# Small square components when three additional primes have high exponents

BRANCH_MAP: ROOT, exact 5, 3², 13², 61⁴. A square component with prime
base at most 10000 must send a prime outside 13, 61 and 17293. If it has
only one such target, the table fixes the base from that target. Lower
and upper bounds on the remaining abundancy exclude each resulting pair.
The table allows all powers of the three named primes.
-/

public section

namespace OddPerfect.FiveThirds.FiniteThreeHigh

open Finset

private theorem row_lookup : ∀ z∈rows, rows.lookup z.1=some z.2 := by decide +kernel

theorem small_unique {h x y : ℕ} (hx : (h,x)∈rows) (hy : (h,y)∈rows) : x=y :=
  Option.some.inj ((row_lookup _ hx).symm.trans (row_lookup _ hy))

@[expose] def lower (h x : ℕ) : ℚ := componentAbundancy 131 2 * componentAbundancy 21491 4 *
  componentAbundancy h 4 * componentAbundancy x 2

@[expose] def upper (h x : ℕ) : ℚ := primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
  primeAbundancyLimit 17293 * primeAbundancyLimit h * componentAbundancy x 2 * (1000/997)

private theorem checked_gaps : ∀ z∈rows,
    (2950753/2815321:ℚ)<lower z.1 z.2 ∨ upper z.1 z.2<(2950753/2815321:ℚ) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem row_gap {h x : ℕ} (hx : (h,x)∈rows) :
    (2950753/2815321:ℚ)<componentAbundancy 131 2 * componentAbundancy 21491 4 *
      componentAbundancy h 4 * componentAbundancy x 2 ∨
      primeAbundancyLimit 131 * primeAbundancyLimit 21491 * primeAbundancyLimit 17293 *
        primeAbundancyLimit h * componentAbundancy x 2 * (1000/997)<(2950753/2815321:ℚ) :=
  by simpa only [lower, upper, Prod.fst, Prod.snd] using (checked_gaps (h,x) hx)

theorem no_small_gap {h : ℕ} (hh : 29≤h) :
    primeAbundancyLimit 131 * primeAbundancyLimit 21491 * primeAbundancyLimit 17293 *
      primeAbundancyLimit h * (1000/997)<(2950753/2815321:ℚ) := by
  have lim := primeAbundancyLimit_antitone (by decide : 1<29) hh
  have pol : 0 ≤ primeAbundancyLimit 131 * primeAbundancyLimit 21491 * primeAbundancyLimit 17293 := by decide +kernel
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lim pol) (by norm_num))
    (by decide +kernel)

end OddPerfect.FiveThirds.FiniteThreeHigh
