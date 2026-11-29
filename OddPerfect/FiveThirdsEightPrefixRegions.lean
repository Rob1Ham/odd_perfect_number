module

public import OddPerfect.FiveThirdsEightSecondPrimes
public import OddPerfect.FiveThirdsEightFiftyThreeFull
public import OddPerfect.FiveThirdsEightFortyOnePair
public import OddPerfect.FiveThirdsFortySevenPairs
public import OddPerfect.FiveThirdsFortySevenThirdRange

/-!
# Restrictions on the first three primes of an eight-prime cofactor

BRANCH_MAP: A1.
Closure: after reserving the two fixed bases and the largest prime, identify
the allowed ordered prefixes using the complete interval exclusions.
-/
public section
namespace OddPerfect.FiveThirds
open EightTerminal

theorem eight_prefix_regions {u : ℕ} (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ p∈u.primeFactors, p%3=2) (hk : u.primeFactors.card=8) :
    ∃ a b c d x P : ℕ, P∈u.primeFactors ∧ 10^31<P ∧ freeBases u P=[a,b,c,d,x] ∧
      a<b ∧ b<c ∧ c<d ∧ d<x ∧ x<P ∧ a≤113 ∧
      (59≤a ∨ (c<20000 ∧ d≤12000000 ∧ ((a=29 ∧ 251≤b ∧ b≤700) ∨
        (a=41 ∧ b=71) ∨ (a=47 ∧ ((b=59 ∧ 1487≤c ∧ c<3000) ∨ b=83))))) := by
  obtain ⟨a,b,c,d,x,P,hP,big,hf,ab,bc,cd,dx,xP,amax,cases,_⟩ :=
    eight_prime_size_alternatives hu hsq h hs hk
  refine ⟨a,b,c,d,x,P,hP,big,hf,ab,bc,cd,dx,xP,amax,?_⟩
  rcases cases with ⟨low,_,cmax,dmax⟩|large
  · refine .inr ⟨cmax,dmax,?_⟩
    have opt := eight_second_prime_options hu hsq h hs hP big hf bc cd dx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at low
    rcases low with rfl|rfl|rfl|rfl
    · exact .inl ⟨rfl,opt.1 rfl⟩
    · exact .inr (.inl ⟨rfl,forty_one_second_eq_seventy_one hu hsq h hs hP big rfl hf⟩)
    · refine .inr (.inr ⟨rfl,?_⟩)
      have bs := opt.2.2.1 rfl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at bs
      rcases bs with rfl|rfl|rfl
      · exact .inl ⟨rfl,forty_seven_fifty_nine_third_range hu hsq h hs hP big hf⟩
      · exact (forty_seven_excludes_second hu hsq h hs hP big hf rfl (by simp)).elim
      · exact .inr rfl
    · exact (free_bases_not_fifty_three hu hsq h hs hP big rfl hf).elim
  · exact .inl large

end OddPerfect.FiveThirds
