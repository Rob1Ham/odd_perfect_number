module

public import OddPerfect.FiveThirdsEightCover
public import OddPerfect.FiveThirdsEightReduction
public import OddPerfect.FiveThirdsNineLargePrime
public import OddPerfect.FiveThirdsEightFiftyThreeUpper

/-!
# The large-prime alternatives for an eight-prime cofactor

BRANCH_MAP: A1.
Closure: join the ordered actual prime divisors, the abundance bounds on the
three middle bases, and the modular bound on the largest prime.
-/
public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem small_minimum {a : ℕ} (h29 : 29 ≤ a) (hp : a.Prime) (hm : a%6=5) :
    a ∈ [29,41,47,53] ∨ 59 ≤ a := by
  by_cases h : 59 ≤ a
  · exact .inr h
  apply Or.inl
  have cert : ∀ b : Fin 59, 29 ≤ b.val → b.val.Prime → b.val%6=5 →
      b.val ∈ [29,41,47,53] := by decide +kernel
  exact cert ⟨a,by omega⟩ h29 hp hm

/-- The ordered bounds refer to the same eight primes. With least prime 53 the
second free prime lies below 90. -/
theorem eight_prime_size_alternatives {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hk : u.primeFactors.card=8) :
    ∃ a b c d x P : ℕ, P ∈ u.primeFactors ∧ 10^31 < P ∧
      freeBases u P = [a,b,c,d,x] ∧ a<b ∧ b<c ∧ c<d ∧ d<x ∧ x<P ∧ a≤113 ∧
      ((a ∈ [29,41,47,53] ∧ b<1000 ∧ c<20000 ∧ d≤12000000) ∨ 59≤a) ∧
      (a=53 → b∈[59,71,83,89]) := by
  obtain ⟨a,b,c,d,x,P,hP,hbig,hf,hab,hbc,hcd,hdx,hxP,hset⟩ := eight_ordered_bases hu hsq h hs hk
  have hcard : u.primeFactors.card ≤ 9 := hk.le.trans (by decide)
  obtain ⟨Q,hQ,hQbig⟩ := residual_prime_gt_ten_pow_thirty_one hu hsq h hs hcard
  have hQP : Q≤P := by
    rw [hset] at hQ
    simp only [mem_insert,mem_singleton] at hQ
    rcases hQ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hbig' := hQbig.trans_le hQP
  obtain ⟨q,hq,hqs⟩ := (residual_small_support_extremes hu hsq h hs hcard).1
  have haq : a≤q := by
    have hfree : q∈freeBases u P := mem_freeBases.mpr ⟨hq,by omega,by omega,by omega⟩
    rw [hf] at hfree
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hfree
    rcases hfree with rfl|rfl|rfl|rfl|rfl <;> omega
  refine ⟨a,b,c,d,x,P,hP,hbig',hf,hab,hbc,hcd,hdx,hxP,haq.trans hqs,?_,?_⟩
  · have adm := freeBases_admissible (P:=P) hu hsq h hs a (by simp [hf])
    rcases small_minimum adm.1 adm.2.1 adm.2.2.1 with ha | ha
    · exact .inl ⟨ha,EightCover.smaller_bases hu hsq h hs hP hbig hf ha⟩
    · exact .inr ha
  · rintro rfl
    obtain ⟨p,hp,hp90⟩ := EightTerminal.fifty_three_requires_base_below_90
      (xs := [b,c,d,x]) hu hsq h hs hP hbig' rfl hf
    have hb : b<90 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> omega
    have adm := freeBases_admissible (P:=P) hu hsq h hs b (by simp [hf])
    have tab : ∀ n : Fin 90, 53<n.val → n.val.Prime → n.val%6=5 →
        n.val∈[59,71,83,89] := by decide +kernel
    exact tab ⟨b,hb⟩ hab adm.2.1 adm.2.2.1

end OddPerfect.FiveThirds
