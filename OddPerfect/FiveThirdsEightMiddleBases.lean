module

public import OddPerfect.FiveThirdsEightTerminal

/-!
# The second free base when the smallest is 41 or 47

BRANCH_MAP: A1.
Closure: exclude every five-base interval starting at 41 with all four
following bases above 107, and every interval starting at 47 with all
four following bases above 83. Each test keeps the entire allowed
exponent tail above its first admissible exponent.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal

set_option maxRecDepth 100000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem checked47 : frontCheckAfter [5,11,43,211,691] 1 47 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem checked41 : frontCheckAfter [5,11,31,43,691] 1 41 107 = true := by
  decide +kernel

/-- The least free prime 47 requires another free prime at most 83. -/
theorem forty_seven_requires_base_at_most_83 {u P : ℕ} {xs : List ℕ} (hu : u≠0)
    (hsq : IsSquare u) (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hP : P ∈ u.primeFactors) (hbig : 10^31 < P) (hlen : xs.length=4)
    (hxs : freeBases u P = 47 :: xs) : ∃ p ∈ xs, p ≤ 83 := by
  by_contra! hn
  exact front_excluded_after (trials := [5,11,43,211,691]) (last := 83) (scale := 1)
    hu hsq h hs hP hbig hxs hlen (by decide) (by decide +kernel)
    (fun p hp => hn p hp) checked47

/-- The least free prime 41 requires another free prime at most 107. -/
theorem forty_one_requires_base_at_most_107 {u P : ℕ} {xs : List ℕ} (hu : u≠0)
    (hsq : IsSquare u) (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hP : P ∈ u.primeFactors) (hbig : 10^31 < P) (hlen : xs.length=4)
    (hxs : freeBases u P = 41 :: xs) : ∃ p ∈ xs, p ≤ 107 := by
  by_contra! hn
  exact front_excluded_after (trials := [5,11,31,43,691]) (last := 107) (scale := 1)
    hu hsq h hs hP hbig hxs hlen (by decide) (by decide +kernel)
    (fun p hp => hn p hp) checked41

end OddPerfect.FiveThirds.EightTerminal
