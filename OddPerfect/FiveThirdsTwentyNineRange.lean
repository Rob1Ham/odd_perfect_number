module

public import OddPerfect.FiveThirdsEightTerminal
public import OddPerfect.FiveThirdsIntervalFrontier
public import OddPerfect.FiveThirdsIntervalLast
meta import OddPerfect.FiveThirdsEightTerminal
meta import OddPerfect.FiveThirdsIntervalFrontier
import Mathlib.Tactic.Eval
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# The second free prime when the least prime is 29

BRANCH_MAP: A1.
Closure: exclude both ends of the second-prime interval with a direct lower
index comparison and a finite upper interval certificate.
-/
public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

@[expose] def trials29 : List ℕ := [5,7,23,732541,148123]
private abbrev trialPick := picks trials29 1
private def start29 : List Frame := [frame 700 (mulR lower (finite 29 16)) (mulR upper (up 29)) []]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private def states29 : List Frame := eval% frontier (picks trials29 1) 2 2
  [frame 700 (mulR lower (finite 29 16)) (mulR upper (up 29)) []]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem states_correct : frontier trialPick 2 2 start29 = states29 := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem initial_guards : frontierGuards trialPick 2 2 start29 = true := by decide +kernel

private def tail29 (s : Frame) : Bool :=
  lastSlotCheck trialPick (fun _ => false) 2 s.1 (frameLower s) (frameUpper s) s.2.2.2

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem successful_tails : states29.all tail29 = true := by decide +kernel

private theorem checked_full : frontCheckAfter trials29 1 29 700 := by
  have eq : tail29 = frameCheck trialPick (fun _ => false) 2 := by
    funext s
    exact lastSlotCheck_eq _ _ 2 _ _ _ _
  have ht := successful_tails
  rw [eq] at ht
  have h := frontier_certificate initial_guards states_correct ht
  have hp := List.all_eq_true.mp h _ (List.mem_cons_self (a:=frame 700 (mulR lower (finite 29 16))
    (mulR upper (up 29)) []))
  change partialIndexCheck trialPick (fun _ => false) 4 700 (mulR lower (finite 29 16))
    (mulR upper (up 29)) [] = true at hp
  change (partialIndexCheck trialPick (fun _ => false) 4 700 (mulR lower (finite 29 16))
    (mulR upper (up 29)) [] && true) = true
  simpa using hp


private theorem trial_primes : ∀ q ∈ trials29, q.Prime ∧ q≠13 ∧ q≠61 ∧ (q<29 ∨ q%3=1) := by
  intro q hq
  simp only [trials29,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num

/-- At least one of the last four free primes lies at or below 700. -/
theorem twenty_nine_requires_base_le_seven_hundred {u P : ℕ} {xs : List ℕ} (hu : u≠0)
    (hsq : IsSquare u) (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hP : P∈u.primeFactors) (hbig : 10^31<P) (hlen : xs.length=4)
    (hf : freeBases u P=29::xs) : ∃ p∈xs, p≤700 := by
  by_contra! bound
  exact front_excluded_after hu hsq h hs hP hbig hf hlen (by decide) trial_primes bound checked_full

end OddPerfect.FiveThirds.EightTerminal
