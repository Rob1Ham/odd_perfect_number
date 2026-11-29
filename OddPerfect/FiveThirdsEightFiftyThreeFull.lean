module

public import OddPerfect.FiveThirdsEightFiftyThreeUpper
public import OddPerfect.FiveThirdsEightFiftyThreeFiftyNine
public import OddPerfect.FiveThirdsEightFiftyThreeSeventyOne
public import OddPerfect.FiveThirdsEightFiftyThreeEightyThree
public import OddPerfect.FiveThirdsEightFiftyThreeEightyNine

/-!
# Eliminating least free prime 53 in the eight-prime case

BRANCH_MAP: A1.
Closure: the four possible second primes all give contradictory abundancy
intervals for the three remaining free primes.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal

/-- Above the large-prime cutoff, the five free primes cannot begin with 53. -/
theorem free_bases_not_fifty_three {u P : ℕ} {xs : List ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hP : P ∈ u.primeFactors) (hbig : 10^31<P) (hlen : xs.length=4) :
    freeBases u P ≠ 53::xs := by
  intro hf
  cases xs with
  | nil => simp at hlen
  | cons b xs =>
    have len : xs.length=3 := by simpa using hlen
    have pair := freeBases_sorted u P
    rw [hf,List.pairwise_cons,List.pairwise_cons] at pair
    have h53 := pair.1 b List.mem_cons_self
    obtain ⟨q,hq,h90⟩ := fifty_three_requires_base_below_90 hu hsq h hs hP hbig hlen hf
    have hb : b<90 := by
      rcases List.mem_cons.mp hq with rfl|hq
      · exact h90
      · exact (pair.2.1 q hq).trans h90
    have hmem : b ∈ freeBases u P := hf ▸ List.mem_cons_of_mem _ List.mem_cons_self
    have adm := freeBases_admissible hu hsq h hs b hmem
    have table : ∀ i : Fin 90, (53 : ℕ) < i.val → i.val.Prime → i.val%6=5 →
        i.val∈([59,71,83,89] : List ℕ) := by decide
    have choice := table ⟨b,hb⟩ h53 adm.2.1 adm.2.2.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
    change b=59 ∨ b=71 ∨ b=83 ∨ b=89 at choice
    rcases choice with rfl|rfl|rfl|rfl
    · exact excludes_pair_53_59 hu hsq h hs hP hbig len hf
    · exact excludes_pair_53_71 hu hsq h hs hP hbig len hf
    · exact excludes_pair_53_83 hu hsq h hs hP hbig len hf
    · exact excludes_pair_53_89 hu hsq h hs hP hbig len hf

end OddPerfect.FiveThirds.EightTerminal
