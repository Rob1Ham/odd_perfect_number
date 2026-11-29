module

public import OddPerfect.FiveThirdsEightPrefixRegions
public import OddPerfect.FiveThirdsIntervalFive

/-!
# The three possible least primes of an eight-prime cofactor

BRANCH_MAP: A1.
Closure: apply the five-slot exclusion to an ordered list of the cofactor's
actual prime divisors. The least free prime is 29, 41 or 47.
-/
public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- The complete list of prefixes left once the large-minimum case is excluded. -/
theorem eight_remaining_prefixes {u : ℕ} (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hk : u.primeFactors.card=8) :
    ∃ a b c d x P : ℕ, P∈u.primeFactors ∧ 10^31<P ∧ freeBases u P=[a,b,c,d,x] ∧
      a<b ∧ b<c ∧ c<d ∧ d<x ∧ x<P ∧ c<20000 ∧ d≤12000000 ∧
      ((a=29 ∧ 251≤b ∧ b≤700) ∨ (a=41 ∧ b=71) ∨
       (a=47 ∧ ((b=59 ∧ 1487≤c ∧ c<3000) ∨ b=83))) := by
  obtain ⟨a,b,c,d,x,P,hP,hbig,hf,ab,bc,cd,dx,xP,_,cases⟩ :=
    eight_prefix_regions hu hsq h hs hk
  refine ⟨a,b,c,d,x,P,hP,hbig,hf,ab,bc,cd,dx,xP,?_⟩
  rcases cases with ha | remaining
  · exfalso
    have hcut : 7000000000000 < P := (by decide : 7000000000000 < 10^31).trans hbig
    obtain ⟨lo,hi⟩ := freeBases_product_bounds hu hsq h hs hP (by decide) hcut
    apply large_prime_interval_five_large_min (u.factorization ·) (freeBases_sorted u P)
      (freeBases_admissible hu hsq h hs) lo hi (by simp [hf])
    · intro p hp
      rw [hf] at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> omega
    · rintro _ hp rfl
      exact residual_eighty_three_not_four hu h hs (mem_freeBases.mp hp).1
  · exact remaining

end OddPerfect.FiveThirds
