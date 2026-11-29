module

public import OddPerfect.FiveThirdsLength191RowsA
public import OddPerfect.FiveThirdsLength191RowsB
public import OddPerfect.FiveThirdsLength191RowsC
public import OddPerfect.FiveThirdsLength191RowsD
import Mathlib.Tactic.IntervalCases
import all OddPerfect.FiveThirdsLength53Intervals

/-!
# Four free prime bases beside the length-191 support

BRANCH_MAP: A1.
Closure: The fixed factors 61, 6113, 119843358506928431 and a prime at least
10^32 cannot attain the cofactor index 65/61 with at most four remaining
prime bases of the permitted residues and exponent shapes.
-/

public section
namespace OddPerfect.FiveThirds.Length191Grid
open FourSlotGrid

set_option maxRecDepth 80000
set_option maxHeartbeats 40000000

private theorem small_checked (r : ℕ) (hr : r ≤ 2) : prefixCheck 0 r start = true := by
  interval_cases r <;> decide +kernel

private theorem three_checked : prefixCheck 1 2 start = true := by decide +kernel

/-- Incompatible index bounds for a support containing the length-191 factors. -/
theorem exclude {xs : List ℕ} (e : ℕ → ℕ) (sorted : xs.Pairwise (· < ·))
    (good : ∀ p ∈ xs, p.Prime ∧ p%6=5 ∧ 4≤e p ∧ (e p%6=0 ∨ e p%6=4))
    (hlen : xs.length ≤ 4)
    (lower : componentAbundancy 61 190 * componentAbundancy 6113 4 *
      (xs.map (fun p => componentAbundancy p (e p))).prod ≤ (65/61:ℚ))
    (upper : (65/61:ℚ) ≤ primeAbundancyLimit 61 * primeAbundancyLimit 6113 *
      primeAbundancyLimit 119843358506928431 * primeAbundancyLimit (10^32) *
      (xs.map (fun p => componentAbundancy p (e p))).prod) : False := by
  have lo : val startLower ≤ componentAbundancy 61 190 * componentAbundancy 6113 4 :=
    (times_le _ _).trans (mul_le_mul (lowH_le (p:=61) (by decide) 190)
      (lowH_le (p:=6113) (by decide) 4) (val_nonneg _) (zero_le_one.trans (one_le_componentAbundancy ..)))
  have hi : primeAbundancyLimit 61 * primeAbundancyLimit 6113 *
      primeAbundancyLimit 119843358506928431 * primeAbundancyLimit (10^32) ≤ val startUpper := by decide +kernel
  have nn := zero_le_one.trans (Length53Intervals.prod_one_le e xs)
  have run {d k : ℕ} (len : xs.length=d+k) (cert : prefixCheck d k start=true) : False :=
    FourSlotPrefix.prefixCheck_sound bins_cover e sorted (fun p hp => by have := (good p hp).2.1; change 5 ≤ p; omega)
      good len cert ((mul_le_mul_of_nonneg_right lo nn).trans lower)
      (upper.trans (mul_le_mul_of_nonneg_right hi nn))
  by_cases small : xs.length ≤ 2
  · exact run (d:=0) (k:=xs.length) (by omega) (small_checked _ small)
  by_cases three : xs.length=3
  · exact run (d:=1) (k:=2) (by omega) three_checked
  · exact run (d:=2) (k:=2) (by omega) (complete_frontier (passA (passB (passC passD))))

end OddPerfect.FiveThirds.Length191Grid
