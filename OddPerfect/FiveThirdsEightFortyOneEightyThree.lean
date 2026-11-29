module

public import OddPerfect.FiveThirdsEightFortyOneFocused
public import OddPerfect.FiveThirdsEightPairChecks
meta import OddPerfect.FiveThirdsEightFortyOneFocused
meta import OddPerfect.FiveThirdsEightPairChecks
import Mathlib.Tactic.Eval

/-!
# Excluding leading free primes 41 and 83

BRANCH_MAP: A1.
Closure: no five-prime free list starting at 41 and 83 meets the
abundancy bounds when the distinguished prime exceeds ten to the thirty-first power.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 20000000

private def states : List Frame := eval% pairFrontier focused41 41 83
private theorem exact_states : pairFrontier focused41 41 83 = states := by decide +kernel
private theorem guards : automaticGuards (focused41 83) 1 2 (pairStart focused41 41 83) :=
  by decide +kernel

private theorem terminals : states.all (fastPair focused41 83) := by
  change (states.drop 0).all (fastPair focused41 83) = true
  apply joinChecks (xs:=states) (p:=fastPair focused41 83) (i:=0) (k:=1)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair focused41 83) (i:=1) (k:=1)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair focused41 83) (i:=2) (k:=2)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair focused41 83) (i:=4) (k:=3)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair focused41 83) (i:=7) (k:=4)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair focused41 83) (i:=11) (k:=6)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair focused41 83) (i:=17) (k:=8)
  · decide +kernel
  apply joinChecks (xs:=states) (p:=fastPair focused41 83) (i:=25) (k:=10)
  · decide +kernel
  decide +kernel

/-- These two primes cannot begin the free list of an eight-prime residual cofactor. -/
theorem excludes_pair_41_83 {u P : ℕ} {xs : List ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀q∈u.primeFactors, q%3=2) (hP : P∈u.primeFactors)
    (hbig : 10^31<P) (hlen : xs.length=3) : freeBases u P ≠ 41::83::xs :=
  no_focused_pair_41 hu hsq h hs hP hbig hlen (certified_pair (choose:=focused41) (a:=41) (b:=83) exact_states guards terminals)

end OddPerfect.FiveThirds.EightTerminal
