module

public import OddPerfect.FiveThirdsEightFortyOneParameters
public import OddPerfect.FiveThirdsEightPairChecks
meta import OddPerfect.FiveThirdsEightFortyOneParameters
meta import OddPerfect.FiveThirdsEightPairChecks
import Mathlib.Tactic.Eval

/-!
# Excluding leading free primes 41 and 107

BRANCH_MAP: A1.
Closure: no five-prime free list starting at 41 and 107 meets the
abundancy bounds when the distinguished prime exceeds ten to the thirty-first power.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 20000000

private def states : List Frame := eval% pairFrontier choose41 41 107
private theorem exact_states : pairFrontier choose41 41 107 = states := by decide +kernel
private theorem guards : automaticGuards (choose41 107) 1 2 (pairStart choose41 41 107) :=
  by decide +kernel

private theorem terminals : states.all (fastPair choose41 107) := by
  change (states.drop 0).all (fastPair choose41 107) = true
  apply joinChecks (xs:=states) (p:=fastPair choose41 107) (i:=0) (k:=1)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair choose41 107) (i:=1) (k:=1)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair choose41 107) (i:=2) (k:=10)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair choose41 107) (i:=12) (k:=21)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair choose41 107) (i:=33) (k:=1)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair choose41 107) (i:=34) (k:=1)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair choose41 107) (i:=35) (k:=10)
  · decide +kernel
  decide +kernel

/-- These two primes cannot begin the free list of an eight-prime residual cofactor. -/
theorem excludes_pair_41_107 {u P : ℕ} {xs : List ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀q∈u.primeFactors, q%3=2) (hP : P∈u.primeFactors)
    (hbig : 10^31<P) (hlen : xs.length=3) : freeBases u P ≠ 41::107::xs :=
  no_pair_41 hu hsq h hs hP hbig hlen (certified_pair (choose:=choose41) (a:=41) (b:=107) exact_states guards terminals)

end OddPerfect.FiveThirds.EightTerminal
