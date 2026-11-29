module

public import OddPerfect.FiveThirdsEightFortyOneParameters
public import OddPerfect.FiveThirdsEightPairChecks
meta import OddPerfect.FiveThirdsEightFortyOneParameters
meta import OddPerfect.FiveThirdsEightPairChecks
import Mathlib.Tactic.Eval

/-!
# Excluding leading free primes 41 and 101

BRANCH_MAP: A1.
Closure: no five-prime free list starting at 41 and 101 meets the
abundancy bounds when the distinguished prime exceeds ten to the thirty-first power.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 20000000

private def states : List Frame := eval% pairFrontier choose41 41 101
private theorem exact_states : pairFrontier choose41 41 101 = states := by decide +kernel
private theorem guards : automaticGuards (choose41 101) 1 2 (pairStart choose41 41 101) :=
  by decide +kernel

private theorem terminals : states.all (fastPair choose41 101) := by
  change (states.drop 0).all (fastPair choose41 101) = true
  apply joinChecks (i:=0) (k:=2)
  · decide +kernel
  apply joinChecks (i:=2) (k:=4)
  · decide +kernel
  apply joinChecks (i:=6) (k:=9)
  · decide +kernel
  decide +kernel

/-- These two primes cannot begin the free list of an eight-prime residual cofactor. -/
theorem excludes_pair_41_101 {u P : ℕ} {xs : List ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀q∈u.primeFactors, q%3=2) (hP : P∈u.primeFactors)
    (hbig : 10^31<P) (hlen : xs.length=3) : freeBases u P ≠ 41::101::xs :=
  no_pair_41 hu hsq h hs hP hbig hlen (certified_pair exact_states guards terminals)

end OddPerfect.FiveThirds.EightTerminal
