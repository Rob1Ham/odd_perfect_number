module

public import OddPerfect.FiveThirdsResidualFloor8273
public import OddPerfect.FiveThirdsResidualSlotsRows
import OddPerfect.FiveThirdsResidualFloorLong
import OddPerfect.FiveThirdsResidualFloorMiddle
import Mathlib.Tactic.NormNum.Prime

/-!
# Residual prime floors for twenty new three-free-base rows

BRANCH_MAP: A1. Any prime factor left after dividing the length-n geometric
sum by the two named outputs exceeds the cutoff for that row.
-/

public section
namespace OddPerfect.FiveThirds.ResidualFloor

open ResidualSlots

theorem floor_of_new_row {r : Row} (row : r ∈ regularRows) (h431 : r.length ≠ 431)
    (h521 : r.length ≠ 521) {q : ℕ} (prime : q.Prime)
    (factor : q ∣ residual r.length r.a r.b) : r.cutoff < q := by
  simp only [regularRows, List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h431 rfl).elim
  · exact (h521 rfl).elim
  · exact residual_floor checked_1583 (by norm_num) ⟨791, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_1601 (by norm_num) ⟨800, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_1811 (by norm_num) ⟨905, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_2819 (by norm_num) ⟨1409, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_2927 (by norm_num) ⟨1463, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_3761 (by norm_num) ⟨1880, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_5039 (by norm_num) ⟨2519, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_5273 (by norm_num) ⟨2636, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_5309 (by norm_num) ⟨2654, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_5441 (by norm_num) ⟨2720, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_6173 (by norm_num) ⟨3086, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_6287 (by norm_num) ⟨3143, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_6299 (by norm_num) ⟨3149, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_6473 (by norm_num) ⟨3236, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_6827 (by norm_num) ⟨3413, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact floor_8273 prime factor
  · exact residual_floor checked_8297 (by norm_num) ⟨4148, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_8663 (by norm_num) ⟨4331, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_9929 (by norm_num) ⟨4964, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor
  · exact residual_floor checked_10799 (by norm_num) ⟨5399, rfl⟩
      (by decide +kernel) (by decide +kernel) prime factor

end OddPerfect.FiveThirds.ResidualFloor
