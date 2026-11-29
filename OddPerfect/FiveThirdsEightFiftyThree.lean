module

public import OddPerfect.FiveThirdsEightTerminal

/-!
# The least-base 53 case in the eight-prime residual interval

BRANCH_MAP: A1.
Closure: exclude a sorted residual support with five free primes starting
at 53 once the distinguished prime exceeds ten to the thirty-first power.
-/

public section

namespace OddPerfect.FiveThirds.EightTerminal

@[expose] def trials53 : List ℕ := [5,7,11,17,19,23,29,31,37,41,43,47]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem checked_from_149 : frontCheckAfter trials53 (10^15) 53 148 = true := by decide +kernel

/-- If 53 is the least free prime, one of the four remaining free primes is below 149. -/
theorem fifty_three_requires_base_below_149 {u P : ℕ} {xs : List ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hP : P ∈ u.primeFactors) (hbig : 10^31 < P) (hlen : xs.length=4)
    (hxs : freeBases u P = 53::xs) : ∃ p ∈ xs, p<149 := by
  by_contra! hn
  exact front_excluded_after hu hsq h hs hP hbig hxs hlen (by decide) (by decide)
    (fun p hp => by have := hn p hp; omega) checked_from_149

end OddPerfect.FiveThirds.EightTerminal
