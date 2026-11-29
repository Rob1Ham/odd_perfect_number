module

public import OddPerfect.FiveThirdsEightPairRange

/-!
# A third-prime cutoff above the pair 47 and 59

BRANCH_MAP: A1.
Closure: the residual product intervals exclude all five-prime free lists
starting at 47 and 59 when the three following bases are at least 3000.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem checked_tail : prefixCheck (fun p => picks [5,11,43] 1 p)
    2999 3 [47,59] prefixLower prefixUpper := by decide +kernel

/-- A list beginning at 47 and 59 has another free prime less than 3000. -/
theorem forty_seven_fifty_nine_third_below_3000 {u P : ℕ} {xs : List ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hf : freeBases u P=47::59::xs) (hlen : xs.length=3) : ∃ p∈xs, p<3000 := by
  by_contra! hn
  exact two_prime_exclusion_after (last:=2999) (scale:=fun _ => 1) (trials:=[5,11,43])
    hu hsq h hs hP hbig hf hlen (by decide) (by decide +kernel)
    (fun p hp => hn p hp) checked_tail

end OddPerfect.FiveThirds.EightTerminal
