module

public import OddPerfect.FiveThirdsEightFortyOneParameters
public import OddPerfect.FiveThirdsEightMiddleBases

/-!
# The possible second bases above 41

BRANCH_MAP: A1.
Closure: restrict the second free prime to five values when 41 is the least
free prime and the distinguished prime exceeds ten to the thirty-first power.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal

private theorem lower_three {b : ℕ} (hb : b∈[47,53,59]) :
    prefixCheck (choose41 b) b 3 [41,b] prefixLower prefixUpper := by
  have test : ([47,53,59] : List ℕ).all (fun p =>
      prefixCheck (choose41 p) p 3 [41,p] prefixLower prefixUpper) = true := by decide +kernel
  exact List.all_eq_true.mp test b hb

/-- The possible second free prime when the free list begins at 41. -/
theorem forty_one_second_candidates {u P b : ℕ} {xs : List ℕ} (hu : u≠0)
    (hsq : IsSquare u) (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hP : P∈u.primeFactors) (hbig : 10^31<P) (hlen : xs.length=3)
    (hfree : freeBases u P = 41::b::xs) : b∈[71,83,89,101,107] := by
  have ord := freeBases_sorted u P
  rw [hfree,List.pairwise_cons,List.pairwise_cons] at ord
  have h41 := ord.1 b List.mem_cons_self
  obtain ⟨q,hq,h107⟩ := forty_one_requires_base_at_most_107 hu hsq h hs hP hbig
    (by simp [hlen]) hfree
  have hb107 : b≤107 := by
    rcases List.mem_cons.mp hq with rfl | hm
    · omega
    · exact (ord.2.1 q hm).le.trans h107
  have hm : b∈freeBases u P := hfree ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have had := freeBases_admissible hu hsq h hs b hm
  have mask : ∀ i : Fin 108, 41 < i.val → i.val.Prime → i.val%6=5 →
      i.val∈([47,53,59]++[71,83,89,101,107] : List ℕ) := by decide
  have hc := mask ⟨b,by omega⟩ h41 had.2.1 had.2.2.1
  apply (List.mem_append.mp hc).resolve_left
  intro hb
  exact no_pair_41 hu hsq h hs hP hbig hlen (lower_three hb) hfree

end OddPerfect.FiveThirds.EightTerminal
