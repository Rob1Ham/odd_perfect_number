module

public import OddPerfect.FiveThirdsEightFortyOneSecond
public import OddPerfect.FiveThirdsEightFortyOneEightyThree
public import OddPerfect.FiveThirdsEightFortyOneEightyNine
public import OddPerfect.FiveThirdsEightFortyOneOneHundredOne
public import OddPerfect.FiveThirdsEightFortyOneOneHundredSeven

/-!
# The second free prime after 41

BRANCH_MAP: A1.
Closure: the four excluded prime pairs leave 71 as the unique possible
second free prime when the least free prime is 41.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal

/-- In the eight-prime residual branch, a free list starting at 41 must continue with 71. -/
theorem forty_one_second_eq_seventy_one {u P b : ℕ} {xs : List ℕ} (hu : u≠0)
    (hsq : IsSquare u) (h : ResidualBalance u) (hs : ∀q∈u.primeFactors, q%3=2)
    (hP : P∈u.primeFactors) (hbig : 10^31<P) (hlen : xs.length=3)
    (hfree : freeBases u P = 41::b::xs) : b=71 := by
  have classified := forty_one_second_candidates hu hsq h hs hP hbig hlen hfree
  simp only [List.mem_cons,List.not_mem_nil,or_false] at classified
  rcases classified with hb | rfl | rfl | rfl | rfl
  · exact hb
  · exact (excludes_pair_41_83 hu hsq h hs hP hbig hlen hfree).elim
  · exact (excludes_pair_41_89 hu hsq h hs hP hbig hlen hfree).elim
  · exact (excludes_pair_41_101 hu hsq h hs hP hbig hlen hfree).elim
  · exact (excludes_pair_41_107 hu hsq h hs hP hbig hlen hfree).elim

end OddPerfect.FiveThirds.EightTerminal
