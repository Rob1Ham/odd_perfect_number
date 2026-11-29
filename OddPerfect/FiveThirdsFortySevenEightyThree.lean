module

public import OddPerfect.FiveThirdsEightPrefixInterval
public import OddPerfect.FiveThirdsIntervalFrontier
public import OddPerfect.FiveThirdsIntervalAutomatic
public meta import OddPerfect.FiveThirdsIntervalFrontier
public meta import OddPerfect.FiveThirdsEightPrefixInterval
import Mathlib.Tactic.Eval
import Mathlib.Tactic.NormNum.Prime

/-!
# The first two free primes 47 and 83

BRANCH_MAP: A1.
Closure: Exclude the fixed pair 47, 83 among eight residual primes.

The trial divisors put the exponent at 47 at least at 12 and the exponent
at 83 at least at 10. Only the free prime 179 needs its exponent-six value
separated from its remaining tail.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

local notation "pairTrials" => ([11,29,43,134707,48037081] : List ℕ)
local notation "pairScale" => (fun p : ℕ => if p=179 then 10^17 else 1)
local notation "pairPick" => (fun p : ℕ => picks pairTrials (pairScale p) p)
local notation "pairStarts" => prefixFrames pairPick 83 [47,83] prefixLower prefixUpper

set_option Elab.async false

private def pairStates : List Frame := eval% frontier pairPick 1 2 pairStarts

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem pair_states_exact : frontier pairPick 1 2 pairStarts = pairStates := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
private theorem pair_guards : frontierGuards pairPick 1 2 pairStarts = true := by decide +kernel

private def pairTerminal (s : Frame) : Bool :=
  automaticCheck pairPick (fun _ => false) 2 s.1 (frameLower s) (frameUpper s) s.2.2.2

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem pair_terminals : pairStates.all pairTerminal = true := by decide +kernel

set_option maxRecDepth 80000 in
private theorem pair_complete : prefixCheck pairPick 83 3 [47,83] prefixLower prefixUpper := by
  have fe : pairTerminal = frameCheck pairPick (fun _ => false) 2 := by
    funext s
    exact automaticCheck_eq _ _ 2 _ _ _ _
  have ht : pairStates.all (frameCheck pairPick (fun _ => false) 2) := by rw [← fe]; exact pair_terminals
  rw [prefixCheck_eq]
  exact frontier_certificate pair_guards pair_states_exact ht

/-- A residual product with distinguished prime above 10³¹ cannot have
47 and 83 as its first two free primes when three other free primes remain. -/
theorem forty_seven_eighty_three_excluded {u P : ℕ} {xs : List ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hfree : freeBases u P = 47::83::xs) (hlen : xs.length=3) : False := by
  apply two_prime_exclusion (trials:=pairTrials) (scale:=pairScale) hu hsq h hs hP hbig hfree hlen
    (by decide) _ pair_complete
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num

end OddPerfect.FiveThirds.EightTerminal
