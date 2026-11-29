module

public import OddPerfect.FiveThirdsResidualFloor
import Mathlib.Tactic.NormNum.Prime

/-!
# Every remaining prime at length 8273 exceeds one hundred million

BRANCH_MAP: A1. After reserving the two named geometric-sum factors, every
residual prime lies above the cutoff in the three-free-base interval test.
-/

public section
namespace OddPerfect.FiveThirds.ResidualFloor

private theorem checked8273 : floorCheck 8273 16547 711479 (10^8) 13 = true := by decide +kernel

/-- This floor imposes no residue or support restriction on q. -/
theorem floor_8273 {q : ℕ} (hq : q.Prime) (dvd : q ∣ residual 8273 16547 711479) : 10^8 < q :=
  residual_floor (n := 8273) (a := 16547) (b := 711479) (depth := 13) checked8273
    (by norm_num) ⟨4136,rfl⟩ (by decide +kernel) (by decide +kernel) hq dvd

end OddPerfect.FiveThirds.ResidualFloor
