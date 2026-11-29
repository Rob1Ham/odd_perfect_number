module

public import OddPerfect.FiveThirdsFortySevenThird

/-!
# The third free prime after 47 and 59

BRANCH_MAP: A1.
Closure: the first three finite abundancy factors and the two reserved ones
give the lower endpoint. The interval certificate gives the upper endpoint.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal

/-- The third free prime lies in the interval from 1487 to 2999,
inclusive, whenever the first two are 47 and 59. -/
theorem forty_seven_fifty_nine_third_range {u P c d x : ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hf : freeBases u P=[47,59,c,d,x]) : 1487≤c ∧ c<3000 := by
  have adm := freeBases_admissible (P:=P) hu hsq h hs
  have cm : c∈freeBases u P := by simp [hf]
  refine ⟨?_,?_⟩
  · by_contra! hc
    have h6 := (adm c cm).2.2.1
    have hc' : c≤1483 := by omega
    let f := fun p => componentAbundancy p (u.factorization p)
    have low {p : ℕ} (hp : p∈freeBases u P) : componentAbundancy p 4≤f p :=
      (componentAbundancy_strictMono (adm p hp).2.1.pos).monotone (adm p hp).2.2.2.2.2.1
    have cm' := (componentAbundancy_antitone (adm c cm).2.1.pos hc' 4).trans (low cm)
    have fp (p : ℕ) : 1≤f p := one_le_componentAbundancy _ _
    have fn (p : ℕ) : 0≤f p := zero_le_one.trans (fp p)
    have h0 (p e : ℕ) : 0≤componentAbundancy p e := zero_le_one.trans (one_le_componentAbundancy _ _)
    have tail := le_mul_of_one_le_right (fn c) (one_le_mul_of_one_le_of_one_le (fp d) (fp x))
    have next := mul_le_mul (low (by simp [hf] : 59∈freeBases u P)) (cm'.trans tail)
      (h0 1483 4) (fn 59)
    have front := mul_le_mul (low (by simp [hf] : 47∈freeBases u P)) next
      (mul_nonneg (h0 59 4) (h0 1483 4)) (fn 47)
    obtain ⟨bound,_⟩ := freeBases_product_bounds hu hsq h hs hP (by decide) hbig
    change _ * ((freeBases u P).map f).prod < _ at bound
    rw [hf] at bound
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at bound
    have impossible := (mul_le_mul_of_nonneg_left front (mul_nonneg (h0 131 10) (h0 21491 28))).trans_lt bound
    exact (by decide +kernel : ¬(componentAbundancy 131 10 * componentAbundancy 21491 28 *
      (componentAbundancy 47 4 * (componentAbundancy 59 4 * componentAbundancy 1483 4)) <
      (2950753/2815321:ℚ))) impossible
  · obtain ⟨p,hp,hlt⟩ := forty_seven_fifty_nine_third_below_3000
      (xs:=[c,d,x]) hu hsq h hs hP hbig hf rfl
    have sorted := freeBases_sorted u P
    rw [hf,List.pairwise_cons,List.pairwise_cons,List.pairwise_cons] at sorted
    rcases List.mem_cons.mp hp with rfl|hp'
    · exact hlt
    · exact (sorted.2.2.1 p hp').trans hlt

end OddPerfect.FiveThirds.EightTerminal
