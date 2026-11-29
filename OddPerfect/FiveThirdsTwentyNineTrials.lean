module

public import OddPerfect.FiveThirdsEightPairTable
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime

/-!
# Forbidden outputs when the least free prime is 29

BRANCH_MAP: A1.
Closure: certify each trial prime used when subdividing exponents in the
second-prime interval. The large primes remove individual small exponents.
-/
public section
namespace OddPerfect.FiveThirds.EightTerminal

@[expose] def pairTrials29 : List ℕ :=
  [5,7,11,17,19,23,43,139,148123,732541,33505187587603,131327761273,251059142817757,309277]

private theorem output17 : Nat.Prime 33505187587603 := by
  primality (cert := .witnesses [
    .lucas {root := 3, primeFactors := [2,3,17,43,7639121657]},
    .lucas {root := 3, primeFactors := [2,43,2039,10891]}])
    [(by norm_num : Nat.Prime 2039), (by norm_num : Nat.Prime 10891)]

private theorem output23 : Nat.Prime 131327761273 := by
  primality (cert := .witnesses [
    .lucas {root := 5, primeFactors := [2,3,23,83,2866417]},
    .lucas {root := 13, primeFactors := [2,3,7,19,449]}])

private theorem output7 : Nat.Prime 251059142817757 := by
  primality (cert := .witnesses [
    .lucas {root := 14, primeFactors := [2,3,7,13,43,251,1471,1609]}])
    [(by norm_num : Nat.Prime 1471), (by norm_num : Nat.Prime 1609)]

theorem pair_trials_29_allowed : ∀ q∈pairTrials29,
    q.Prime ∧ q≠13 ∧ q≠61 ∧ (q<29 ∨ q%3=1) := by
  intro q hq
  simp only [pairTrials29,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨?_,by decide,by decide,by decide⟩
  all_goals first | exact output17 | exact output23 | exact output7 | norm_num

end OddPerfect.FiveThirds.EightTerminal
