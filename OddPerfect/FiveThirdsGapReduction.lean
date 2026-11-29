module

public import OddPerfect.FiveThirdsGapCounts
public import OddPerfect.FiveThirdsGapPairFloors

/-!
# The remaining fourth primes after the index-gap test

BRANCH_MAP: ROOT (five-thirds).
Closure: The complement of the certified gap survivors is impossible under the
ordered perfect-number hypotheses. A second test forces exponent four at x.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- Every perfect number in the ordered support interval obeys the checked restrictions. -/
theorem recurring_gap_reduction_of_perfect {t u x y p : ℕ}
    (hperfect : (5*(3^2*13^2*(61^4*t))).Perfect)
    (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u<x) (hxy : x<y) (hyp : y<p)
    (hx : 5000000000 ≤ x) (hx' : x<25000000000) :
    u ∈ gapSurvivors ∧ 10 ≤ t.factorization u ∧ t.factorization x = 4 := by
  obtain ⟨ht,hsq,h⟩ := recurring_prefix_residual_data hperfect hsupp hu hux hxy hyp
  obtain ⟨hm,_,_,hp,_⟩ := gap_row_inputs ht hsq h hs hsupp hu huR hux hxy hyp hx hx'
  obtain ⟨umin,umax,_,_⟩ := mem_prefixCandidates_iff.mp hm
  have yhi := (recurring_prefix_exponent_and_bounds ht hsq h hs hsupp hu huR hux hxy hyp hx hx').2.1
  have hfu := prefix_gap_fourth_ten ht hsq h hs hsupp umin umax hx hx' hxy yhi hp
  have hxm : x ∈ t.primeFactors := by simp [hsupp]
  have xp := Nat.prime_of_mem_primeFactors hxm
  have heven := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq x xp)
  have hpos := xp.factorization_pos_of_dvd ht (Nat.dvd_of_mem_primeFactors hxm)
  have h3 := three_not_dvd_residual_length ht h hs hxm
  have h4 : 4 ≤ t.factorization x := by omega
  have fail (e : ℕ) (he : e ≤ t.factorization x) : gapRowCheckAt u 10 e = false := by
    cases hbool : gapRowCheckAt u 10 e
    · rfl
    · exact (gap_row_impossible_at ht hsq h hs hsupp hu huR hux hxy hyp hx hx' he hfu hbool).elim
  have hm' : u ∈ gapSurvivors := mem_filter.mpr ⟨hm,fail 4 h4⟩
  refine ⟨hm',hfu,?_⟩
  by_contra hne
  have hm6 : u ∈ gapHigherSurvivors := mem_filter.mpr ⟨hm',fail 6 (by omega)⟩
  rw [Finset.card_eq_zero.mp gapHigherSurvivors_card] at hm6
  exact Finset.notMem_empty u hm6

end OddPerfect.FiveThirds
