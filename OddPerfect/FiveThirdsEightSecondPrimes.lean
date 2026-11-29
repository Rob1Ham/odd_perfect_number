module

public import OddPerfect.FiveThirdsEightCases
public import OddPerfect.FiveThirdsEightMiddleBases
public import OddPerfect.FiveThirdsTwentyNineRange

/-!
# The second free prime in the four small-minimum cases

BRANCH_MAP: A1.
Closure: combine a strict lower index bound with the certified upper intervals.
This leaves five second primes for minimum 41, three for 47, four for 53,
and the interval from 251 to 700 for 29.
-/
public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem insufficient_of_second_le {u P a b c d x B : ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q∈u.primeFactors, q%3=2) (hP : P∈u.primeFactors)
    (hbig : 7000000000000<P) (hf : freeBases u P=[a,b,c,d,x]) (hb : b≤B)
    (hbad : (2950753/2815321 : ℚ) ≤ componentAbundancy 131 10 * componentAbundancy 21491 28 *
      (componentAbundancy a 4 * componentAbundancy B 4)) : False := by
  obtain ⟨lo,_⟩ := freeBases_product_bounds hu hsq h hs hP (by decide) hbig
  let f := fun p => componentAbundancy p (u.factorization p)
  change _ * ((freeBases u P).map f).prod < _ at lo
  rw [hf] at lo
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at lo
  have adm := freeBases_admissible (P:=P) hu hsq h hs
  have low {p : ℕ} (hp : p ∈ freeBases u P) : componentAbundancy p 4 ≤ f p :=
    (componentAbundancy_strictMono (adm p hp).2.1.pos).monotone (adm p hp).2.2.2.2.2.1
  have ax := low (p:=a) (by simp [hf])
  have bm : b∈freeBases u P := by simp [hf]
  have bx := (componentAbundancy_antitone (adm b bm).2.1.pos hb 4).trans (low bm)
  have fp (p : ℕ) : 1≤f p := one_le_componentAbundancy _ _
  have tail : 1≤f c * (f d * f x) := one_le_mul_of_one_le_of_one_le (fp c)
    (one_le_mul_of_one_le_of_one_le (fp d) (fp x))
  have middle := (le_mul_of_one_le_right (zero_le_one.trans (fp b)) tail)
  have body := mul_le_mul ax (bx.trans middle) (zero_le_one.trans (one_le_componentAbundancy _ _))
    (zero_le_one.trans (fp a))
  have kk := mul_nonneg (zero_le_one.trans (one_le_componentAbundancy 131 10))
    (zero_le_one.trans (one_le_componentAbundancy 21491 28))
  exact (not_lt_of_ge hbad) ((mul_le_mul_of_nonneg_left body kk).trans_lt lo)

private theorem next_le {b c d x M : ℕ} (bc : b<c) (cd : c<d) (dx : d<x)
    (hh : ∃ p∈[b,c,d,x], p≤M) : b≤M := by
  obtain ⟨p,hp,hm⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> omega

/-- The limits and lists concern the second free prime after setting aside
131, 21491 and the largest prime. -/
theorem eight_second_prime_options {u P a b c d x : ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q∈u.primeFactors, q%3=2) (hP : P∈u.primeFactors)
    (hbig : 10^31<P) (hf : freeBases u P=[a,b,c,d,x]) (bc : b<c) (cd : c<d) (dx : d<x) :
    (a=29 → 251≤b ∧ b≤700) ∧ (a=41 → b∈[71,83,89,101,107]) ∧
    (a=47 → b∈[59,71,83]) ∧ (a=53 → b∈[59,71,83,89]) := by
  have hcut : 7000000000000<P := (by decide : 7000000000000<10^31).trans hbig
  have adm := freeBases_admissible (P:=P) hu hsq h hs b (by simp [hf])
  have sorted := freeBases_sorted u P
  rw [hf] at sorted
  have ab := (List.pairwise_cons.mp sorted).1 b (by simp)
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    have bound := next_le bc cd dx (EightTerminal.twenty_nine_requires_base_le_seven_hundred
      (xs:=[b,c,d,x]) hu hsq h hs hP hbig rfl hf)
    refine ⟨?_,bound⟩
    by_contra! small
    have tab : ∀ k : Fin 251, k.val.Prime → k.val%6=5 → k.val≤239 := by decide +kernel
    exact insufficient_of_second_le hu hsq h hs hP hcut hf
      (tab ⟨b,small⟩ adm.2.1 adm.2.2.1) (by decide +kernel)
  · rintro rfl
    have hb := next_le bc cd dx (EightTerminal.forty_one_requires_base_at_most_107
      (xs:=[b,c,d,x]) hu hsq h hs hP hbig rfl hf)
    have low : 59<b := by
      by_contra! hh
      exact insufficient_of_second_le hu hsq h hs hP hcut hf hh (by decide +kernel)
    have tab : ∀ k : Fin 108, 59<k.val → k.val.Prime → k.val%6=5 →
      k.val∈[71,83,89,101,107] := by decide +kernel
    exact tab ⟨b,by omega⟩ low adm.2.1 adm.2.2.1
  · rintro rfl
    have hb := next_le bc cd dx (EightTerminal.forty_seven_requires_base_at_most_83
      (xs:=[b,c,d,x]) hu hsq h hs hP hbig rfl hf)
    have low : 53<b := by
      by_contra! hh
      exact insufficient_of_second_le hu hsq h hs hP hcut hf hh (by decide +kernel)
    have tab : ∀ k : Fin 84, 53<k.val → k.val.Prime → k.val%6=5 →
      k.val∈[59,71,83] := by decide +kernel
    exact tab ⟨b,by omega⟩ low adm.2.1 adm.2.2.1
  · rintro rfl
    have small := EightTerminal.fifty_three_requires_base_below_90
      (xs:=[b,c,d,x]) hu hsq h hs hP hbig rfl hf
    have hh : ∃ p ∈ [b,c,d,x], p≤89 := by obtain ⟨p,hp,ht⟩ := small; exact ⟨p,hp,by omega⟩
    have hb := next_le bc cd dx hh
    have tab : ∀ k : Fin 90, 53<k.val → k.val.Prime → k.val%6=5 →
      k.val∈[59,71,83,89] := by decide +kernel
    exact tab ⟨b,by omega⟩ ab adm.2.1 adm.2.2.1

end OddPerfect.FiveThirds
