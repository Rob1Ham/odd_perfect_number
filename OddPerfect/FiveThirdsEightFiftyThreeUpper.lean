module
public import OddPerfect.FiveThirdsEightFiftyThree
/-!
# The smaller free bases above 53

BRANCH_MAP: A1.
Closure: in the residual support with least free prime 53 and a distinguished
prime above ten to the thirty-first power, another free prime is at most 89.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem checked_from_90 : frontCheckAfter trials53 1 53 89 = true := by decide +kernel

/-- If 53 is the least free prime, one of the four remaining free primes is below 90. -/
theorem fifty_three_requires_base_below_90 {u P : ℕ} {xs : List ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hP : P ∈ u.primeFactors) (hbig : 10^31 < P) (hlen : xs.length=4)
    (hxs : freeBases u P = 53::xs) : ∃ p ∈ xs, p<90 := by
  by_contra! hn
  exact front_excluded_after hu hsq h hs hP hbig hxs hlen (by decide) (by decide)
    (fun p hp => by have := hn p hp; omega) checked_from_90

end OddPerfect.FiveThirds.EightTerminal
