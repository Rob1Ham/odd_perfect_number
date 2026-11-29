module

public import OddPerfect.FiveThirdsEightMiddleBases
public import OddPerfect.FiveThirdsFortySevenPairs
public import OddPerfect.FiveThirdsFortySevenFiftyNine
public import OddPerfect.FiveThirdsFortySevenEightyThree

/-!
# Excluding 47 as the least of five free primes

BRANCH_MAP: A1.
Closure: the second free prime is at most 83. Its four admissible prime
values each violate the exact residual product interval.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal

/-- With five free primes and largest prime above ten to the thirty-first
power, the smallest free prime differs from 47. -/
theorem free_bases_not_forty_seven {u P : ℕ} {xs : List ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hlen : xs.length=4) : freeBases u P ≠ 47::xs := by
  intro hfree
  obtain _ | ⟨b,ys⟩ := xs
  · simp at hlen
  have hthree : ys.length=3 := by simpa using hlen
  obtain ⟨p,hp,h83⟩ := forty_seven_requires_base_at_most_83 hu hsq h hs hP hbig hlen hfree
  have hsorted := freeBases_sorted u P
  rw [hfree,List.pairwise_cons,List.pairwise_cons] at hsorted
  have lower : 47<b := hsorted.1 b (by simp)
  have upper : b≤83 := by
    rcases List.mem_cons.mp hp with rfl|hp'
    · exact h83
    · exact (hsorted.2.1 p hp').le.trans h83
  have hadm := freeBases_admissible (P:=P) hu hsq h hs b (by simp [hfree])
  have finiteSet : ∀ n : Fin 84, 47<n.val → n.val.Prime → n.val%6=5 →
      n.val ∈ [53,59,71,83] := by decide +kernel
  have options := finiteSet ⟨b,by omega⟩ lower hadm.2.1 hadm.2.2.1
  change b ∈ [53,59,71,83] at options
  simp only [List.mem_cons,List.mem_singleton] at options
  rcases options with rfl|rfl|rfl|rfl
  · exact forty_seven_excludes_second hu hsq h hs hP hbig hfree hthree (by simp)
  · exact forty_seven_fifty_nine_excluded hu hsq h hs hP hbig hfree hthree
  · exact forty_seven_excludes_second hu hsq h hs hP hbig hfree hthree (by simp)
  · exact forty_seven_eighty_three_excluded hu hsq h hs hP hbig hfree hthree

end OddPerfect.FiveThirds.EightTerminal
