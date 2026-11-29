module

public import OddPerfect.FiveThirdsResidualFloor
import Mathlib.Tactic.NormNum.Prime

/-!
# Billion-scale prime-factor floors for the ten highest lengths

BRANCH_MAP: A1. For each listed prime n the order of 61 forces every
prime dividing its geometric sum to be one modulo 2n. The ten balanced
products cover 459654 progression entries through the inclusive cutoff.
-/

public section
namespace OddPerfect.FiveThirds
open ResidualFloor

@[expose] def highFloorLengths : List ℕ :=
  [10739, 10781, 10847, 10853, 10859, 10883, 10889, 10949, 10979, 11003]

private theorem checked_10739 : floorCheck 10739 1 1 (10^9) 16 = true := by decide +kernel

private theorem checked_10781 : floorCheck 10781 1 1 (10^9) 16 = true := by decide +kernel

private theorem checked_10847 : floorCheck 10847 1 1 (10^9) 16 = true := by decide +kernel

private theorem checked_10853 : floorCheck 10853 1 1 (10^9) 16 = true := by decide +kernel

private theorem checked_10859 : floorCheck 10859 1 1 (10^9) 16 = true := by decide +kernel

private theorem checked_10883 : floorCheck 10883 1 1 (10^9) 16 = true := by decide +kernel

private theorem checked_10889 : floorCheck 10889 1 1 (10^9) 16 = true := by decide +kernel

private theorem checked_10949 : floorCheck 10949 1 1 (10^9) 16 = true := by decide +kernel

private theorem checked_10979 : floorCheck 10979 1 1 (10^9) 16 = true := by decide +kernel

private theorem checked_11003 : floorCheck 11003 1 1 (10^9) 16 = true := by decide +kernel

/-- Every prime factor of the full geometric sum exceeds one billion.
The conclusion only uses the listed prime length and divisibility. -/
theorem high_length_prime_floor {n q : ℕ} (row : n ∈ highFloorLengths) (prime : q.Prime)
    (factor : q ∣ (61^n-1)/60) : 10^9 < q := by
  change q ∣ residual n 1 1 at factor
  simp only [highFloorLengths, List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact residual_floor checked_10739 (by norm_num) ⟨5369,rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_10781 (by norm_num) ⟨5390,rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_10847 (by norm_num) ⟨5423,rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_10853 (by norm_num) ⟨5426,rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_10859 (by norm_num) ⟨5429,rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_10883 (by norm_num) ⟨5441,rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_10889 (by norm_num) ⟨5444,rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_10949 (by norm_num) ⟨5474,rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_10979 (by norm_num) ⟨5489,rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_11003 (by norm_num) ⟨5501,rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor

end OddPerfect.FiveThirds
