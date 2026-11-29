module

public import OddPerfect.FiveThirdsEightPrefixInterval

/-!
# Two exclusions for the second free prime after 47

BRANCH_MAP: A1.
Closure: exclude the fixed pairs (47,53) and (47,71) for five free bases by
testing the three remaining bases against the residual abundancy interval.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal

private def pairChecks (b : ℕ) : Bool :=
  prefixCheck (fun p => picks [5,7,11,43] 1 p) b 3 [47,b] prefixLower prefixUpper

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem easy_checks : ∀ b ∈ [53,71], pairChecks b = true := by decide +kernel

/-- Neither 53 nor 71 can follow 47 in a list of five free bases. -/
theorem forty_seven_excludes_second {u P b : ℕ} {xs : List ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hfree : freeBases u P = 47::b::xs) (hlen : xs.length=3) (hb : b ∈ [53,71]) : False :=
  two_prime_exclusion (scale := fun _ => 1) (trials := [5,7,11,43])
    hu hsq h hs hP hbig hfree hlen (by decide) (by decide +kernel) (easy_checks b hb)

end OddPerfect.FiveThirds.EightTerminal
