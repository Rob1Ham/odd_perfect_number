module

public import OddPerfect.FiveThirdsLength5RowsA
public import OddPerfect.FiveThirdsLength5RowsB
import all OddPerfect.FiveThirdsFourSlotGrid
import Mathlib.Tactic.IntervalCases
import all OddPerfect.FiveThirdsLength53Intervals

/-!
# Four free prime bases beside the length-five support

BRANCH_MAP: A1.
Closure: Once 61, 131, 21491 and a prime at least 10^32 occupy four places,
the exponent intervals and finite search exclude the cofactor index 65/61.
-/

public section
namespace OddPerfect.FiveThirds.Length5Grid
open FourSlotGrid

set_option maxRecDepth 80000
set_option maxHeartbeats 40000000

private theorem small_checked {z : ℕ × ℕ} (hz : z ∈ fixedBins) (r : ℕ) (hr : r ≤ 2) :
    prefixCheck 0 r (start z) = true := by
  have all : fixedBins.all (fun z => prefixCheck 0 r (start z)) = true := by
    interval_cases r <;> decide +kernel
  exact List.all_eq_true.mp all z hz

private theorem three_checked {z : ℕ × ℕ} (hz : z ∈ fixedBins) : prefixCheck 1 2 (start z) = true := by
  have all : fixedBins.all (fun z => prefixCheck 1 2 (start z)) = true := by decide +kernel
  exact List.all_eq_true.mp all z hz

/-- Incompatible index bounds for a support containing the factors of Φ₅(61). -/
theorem exclude {xs : List ℕ} (e : ℕ → ℕ) (sorted : xs.Pairwise (· < ·))
    (good : ∀ p ∈ xs, p.Prime ∧ p%6=5 ∧ 4≤e p ∧ (e p%6=0 ∨ e p%6=4))
    (hlen : xs.length ≤ 4)
    (shape131 : 4 ≤ e 131 ∧ (e 131%6=0 ∨ e 131%6=4))
    (shape21491 : 4 ≤ e 21491 ∧ (e 21491%6=0 ∨ e 21491%6=4))
    (_away : ∀ p ∈ xs, p ≠ 131 ∧ p ≠ 21491)
    (lower : componentAbundancy 61 190 * componentAbundancy 131 (e 131) *
      componentAbundancy 21491 (e 21491) * (xs.map (fun p => componentAbundancy p (e p))).prod ≤ (65/61:ℚ))
    (upper : (65/61:ℚ) ≤ primeAbundancyLimit 61 * componentAbundancy 131 (e 131) *
      componentAbundancy 21491 (e 21491) * primeAbundancyLimit (10^32) *
      (xs.map (fun p => componentAbundancy p (e p))).prod) : False := by
  obtain ⟨z,hz,lz,uz⟩ := exponentBounds_cover (p:=131) (e:=e 131) (by decide) [4] 6
    (by have := shape131.1; have := shape131.2; simp only [List.mem_singleton]; omega)
  have l61 := lowH_le (p:=61) (by decide) 190
  have lb := (times_le (lowH 61 190) z.1).trans (mul_le_mul l61 lz (val_nonneg _) (zero_le_one.trans (one_le_componentAbundancy 61 190)))
  have l21491 := (lowH_le (p:=21491) (by decide) 4).trans ((componentAbundancy_strictMono (b:=21491) (by decide)).monotone shape21491.1)
  have lo : val (startLower z) ≤ componentAbundancy 61 190 * componentAbundancy 131 (e 131) *
      componentAbundancy 21491 (e 21491) :=
    (times_le _ _).trans (mul_le_mul lb l21491 (val_nonneg _) (mul_nonneg
      (zero_le_one.trans (one_le_componentAbundancy ..)) (zero_le_one.trans (one_le_componentAbundancy ..))))
  have fix61 := limit_le_lim (p:=61) (by decide)
  have u1 := (mul_le_mul fix61 uz (zero_le_one.trans (one_le_componentAbundancy ..)) (val_nonneg _)).trans (le_hiTimes _ _)
  have u2 := (mul_le_mul u1 (le_lim (p:=21491) (by decide) (e 21491))
      (zero_le_one.trans (one_le_componentAbundancy ..)) (val_nonneg _)).trans (le_hiTimes _ _)
  have hi : primeAbundancyLimit 61 * componentAbundancy 131 (e 131) *
      componentAbundancy 21491 (e 21491) * primeAbundancyLimit (10^32) ≤ val (startUpper z) :=
    (mul_le_mul u2 (limit_le_lim (p:=10^32) (by decide)) (by decide +kernel) (val_nonneg _)).trans (le_hiTimes _ _)
  have nn := zero_le_one.trans (Length53Intervals.prod_one_le e xs)
  have run {d k : ℕ} (len : xs.length=d+k) (cert : prefixCheck d k (start z)=true) : False :=
    FourSlotPrefix.prefixCheck_sound bins_cover e sorted (fun p hp => by have := (good p hp).2.1; change 5 ≤ p; omega)
      good len cert ((mul_le_mul_of_nonneg_right lo nn).trans lower)
      (upper.trans (mul_le_mul_of_nonneg_right hi nn))
  by_cases small : xs.length ≤ 2
  · exact run (d:=0) (k:=xs.length) (by omega) (small_checked hz _ small)
  by_cases three : xs.length=3
  · exact run (d:=1) (k:=2) (by omega) (three_checked hz)
  · exact run (d:=2) (k:=2) (by omega) (complete_frontier (passA passB) hz)

end OddPerfect.FiveThirds.Length5Grid
