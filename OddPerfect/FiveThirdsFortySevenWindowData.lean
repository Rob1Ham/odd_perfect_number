module

public import OddPerfect.FiveThirdsEightPrefixInterval
public import OddPerfect.FiveThirdsIntervalWindows
public import OddPerfect.FiveThirdsEightPairChecks
public meta import OddPerfect.FiveThirdsEightPrefixInterval
public meta import OddPerfect.FiveThirdsIntervalWindows
import Mathlib.Tactic.Eval

/-!
# The fixed first two free primes 47 and 59

BRANCH_MAP: A1.
Closure: exclude the only possible abundance intervals after the first free
bases 47 and 59, splitting the exponent-four endpoint at the base 1493.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal.FortySevenFiftyNine
open SpoofBox IntervalCheck

set_option Elab.async false
set_option maxRecDepth 100000

@[expose] def trials : List ℕ :=
  [5,7,11,17,19,23,29,31,37,41,43,67,79,139,211,691,21961,4603327,134707,14050609,3571]

@[expose] def precision (p : ℕ) : ℕ := if p=1493 then p^6 else 1
@[expose] def choice (p : ℕ) := picks trials (precision p) p
@[expose] def starting := prefixFrames choice 59 [47,59] prefixLower prefixUpper
@[expose] def rows : List Frame := eval% frontier choice 1 2 starting

set_option maxHeartbeats 20000000 in
private theorem generated_rows : frontier choice 1 2 starting = rows := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem guarded : frontierGuards choice 1 2 starting = true := by decide +kernel

@[expose] def labeled : List (ℕ × Frame) := rows.map (fun f => (59,f))
@[expose] def windows : List ((ℕ × Frame) × ℕ) := eval% rowWindows labeled

set_option maxHeartbeats 30000000 in
private theorem indexed_windows : rowWindows labeled = windows := by decide +kernel

set_option maxHeartbeats 1000000 in
private theorem valid_windows : labeled.all windowGuard = true := by decide +kernel

/-- The Boolean condition for one interval of at most 6000 candidate integers. -/
@[expose] def windowPass := windowTerminal (fun _ => choice)

private theorem checked_if (hcheck : windows.all windowPass = true) :
    prefixCheck choice 59 3 [47,59] prefixLower prefixUpper := by
  have verdict := window_table_certificate (choose:=fun _ => choice)
    indexed_windows valid_windows hcheck
  have each : rows.all (frameCheck choice (fun _ => false) 2) = true := by
    apply List.all_eq_true.mpr
    intro s hs
    have hm : (59,s) ∈ labeled := by
      show (59,s) ∈ rows.map (fun f => (59,f))
      exact List.mem_map.mpr ⟨s,hs,rfl⟩
    exact List.all_eq_true.mp verdict (59,s) hm
  rw [prefixCheck_eq]
  exact frontier_certificate guarded generated_rows each

/-- A successful check of every window excludes 47 and 59 as the first two free bases. -/
theorem excluded_of_windows {u P : ℕ} {xs : List ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hfree : freeBases u P = 47::59::xs) (hlen : xs.length=3)
    (hcheck : windows.all windowPass = true) : False :=
  two_prime_exclusion (scale:=precision) (trials:=trials) hu hsq h hs hP hbig hfree hlen
    (by decide) (by decide +kernel) (checked_if hcheck)

end OddPerfect.FiveThirds.EightTerminal.FortySevenFiftyNine
