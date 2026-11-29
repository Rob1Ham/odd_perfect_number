module

public import OddPerfect.FiveThirdsEightFiftyThreeParameters
meta import OddPerfect.FiveThirdsEightFiftyThreeParameters
import Mathlib.Tactic.Eval

/-!
# Excluding the free-prime pair 53 and 59

BRANCH_MAP: A1.
Closure: no five-prime free list beginning with 53 and 59 reaches the
residual index when the distinguished prime exceeds ten to the thirty-first power.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 20000000

private def recorded : List Frame := eval% pairFrontier chooseAt53 53 59
private theorem correct : pairFrontier chooseAt53 53 59 = recorded := by decide +kernel
private theorem guards : automaticGuards (chooseAt53 59) 1 2 (pairStart chooseAt53 53 59) := by
  decide +kernel

private theorem join {i k : ℕ}
    (ha : ((recorded.drop i).take k).all (fastPair53 59))
    (hb : (recorded.drop (i+k)).all (fastPair53 59)) :
    (recorded.drop i).all (fastPair53 59) := by
  calc
    _ = ((recorded.drop i).take k ++ (recorded.drop i).drop k).all (fastPair53 59) :=
      congrArg (fun r : List Frame => r.all (fastPair53 59)) (List.take_append_drop k (recorded.drop i)).symm
    _ = true := by simp only [List.all_append,List.drop_drop,ha,hb,Bool.true_and]

set_option maxHeartbeats 20000000 in
private theorem terminals : recorded.all (fastPair53 59) := by
  change (recorded.drop 0).all (fastPair53 59) = true
  apply join (i:=0) (k:=2)
  · decide +kernel
  apply join (i:=2) (k:=3)
  · decide +kernel
  apply join (i:=5) (k:=5)
  · decide +kernel
  apply join (i:=10) (k:=7)
  · decide +kernel
  apply join (i:=17) (k:=9)
  · decide +kernel
  decide +kernel

/-- The leading pair 53 and 59 cannot occur in the eight-prime free list. -/
theorem excludes_pair_53_59 {u P : ℕ} {xs : List ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀q∈u.primeFactors, q%3=2) (hP : P∈u.primeFactors)
    (hbig : 10^31<P) (hlen : xs.length=3) : freeBases u P ≠ 53::59::xs :=
  no_pair_53 hu hsq h hs hP hbig hlen (checked53_pair correct guards terminals)

end OddPerfect.FiveThirds.EightTerminal
