module

public import OddPerfect.FiveThirdsFortySevenFiftyNine.Third1487
public import OddPerfect.FiveThirdsFortySevenFiftyNine.Third1493And1499
public import OddPerfect.FiveThirdsFortySevenFiftyNine.ThirdAbove1499

/-!
# Excluding the free-prime pair 47 and 59

BRANCH_MAP: A1.
Closure: the three consecutive intervals of the certified window table
cover all admissible prime bases and exponents above this fixed pair.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open FortySevenFiftyNine

/-- The prime 59 cannot be the next free base after 47. -/
theorem forty_seven_fifty_nine_excluded {u P : ℕ} {xs : List ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hfree : freeBases u P = 47::59::xs) (hlen : xs.length=3) : False := by
  apply excluded_of_windows hu hsq h hs hP hbig hfree hlen
  change (windows.drop 0).all windowPass = true
  apply joinChecks (i:=0) (k:=125)
  · exact verified_first
  apply joinChecks (i:=125) (k:=109)
  · exact verified_middle
  exact verified_last

end OddPerfect.FiveThirds.EightTerminal
