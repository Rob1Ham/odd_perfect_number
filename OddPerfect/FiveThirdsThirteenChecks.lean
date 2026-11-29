module

public import OddPerfect.FiveThirdsEightFiniteChecks
public import OddPerfect.FiveThirdsFirstCard
public import OddPerfect.FiveThirdsLastSupport
public import OddPerfect.FiveThirdsIntervalAutomatic

/-!
# A finite sufficient test for thirteen distinct primes

BRANCH_MAP: A1.
Closure: reduce the entire exact-four case with at most twelve distinct
primes in 5d to three fixed Boolean computations, including all exponent tails.
-/
public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction IntervalCheck EightTerminal

@[expose] def remainingSupportCheck (ban83 : Bool) (n start : ℕ) : Bool :=
  automaticCheck (choices ban83) (fun xs => xs == exception) n start lowerStart upperStart []

private theorem remaining_eq (ban83 : Bool) (n start : ℕ) :
    remainingSupportCheck ban83 n start=smallSupportCheck ban83 n start :=
  automaticCheck_eq _ _ _ _ _ _ _

/-- The three factors cover four free bases, five free bases all at least
59, and the four smaller possibilities for the least of five free bases. -/
@[expose] def thirteenPrimeCheck : Bool :=
  remainingSupportCheck false 4 28 && remainingSupportCheck true 5 58 && fourMinimaCheck

/-- No unknown bound on primes, exponents, or witnesses occurs in this hypothesis. -/
theorem five_thirds_fourth_card_ge_thirteen_of_check {d : ℕ} (hd : 0<d)
    (h : 3*sigma 1 d=5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card≤2)
    (he : d.factorization 61=4) (hcheck : thirteenPrimeCheck=true) :
    13≤(5*d).primeFactors.card := by
  obtain ⟨⟨ch4,ch5⟩,small⟩ := (by
    simpa only [thirteenPrimeCheck,Bool.and_eq_true,remaining_eq] using hcheck)
  obtain ⟨u,hu,hsq,hb,hs,_,total⟩ := five_thirds_fourth_support_card hd h hc he
  by_contra! low
  have seven := residual_card_ge_seven hu.ne' hsq hb hs
  by_cases hk : u.primeFactors.card=7
  · obtain ⟨P,hP,hbig⟩ := residual_large_prime_of_card_le_nine hu.ne' hsq hb hs (by omega)
    have len := freeBases_length hu.ne' hb hP (show 21491<P by omega)
    have len4 : (freeBases u P).length=4 := by omega
    obtain ⟨lo,hi⟩ := freeBases_product_bounds hu.ne' hsq hb hs hP (by decide) hbig
    apply residual_not_last_seven_support hu.ne' hsq hb hs (P:=P)
    exact large_prime_interval_of_check (ban83:=false) (start:=28) (u.factorization ·)
      (freeBases_sorted u P) (freeBases_admissible hu.ne' hsq hb hs) lo hi
      (fun p hp => by have := (freeBases_admissible hu.ne' hsq hb hs p hp).1; omega)
      (by simp) (len4.symm ▸ ch4)
  have k8 : u.primeFactors.card=8 := by omega
  obtain ⟨a,b,c,t,x,P,hP,hbig,hf,ab,bc,ct,tx,_,_,cases,_⟩ :=
    eight_prime_size_alternatives hu.ne' hsq hb hs k8
  rcases cases with ⟨ha,_,_,_⟩|ha
  · exact four_minima_excluded_of_check hu.ne' hsq hb hs hP hbig hf bc ct tx ha small
  have cut : 7000000000000<P := (by decide : 7000000000000<10^31).trans hbig
  obtain ⟨lo,hi⟩ := freeBases_product_bounds hu.ne' hsq hb hs hP (by decide) cut
  have none := large_prime_interval_of_check (ban83:=true) (start:=58)
    (u.factorization ·) (freeBases_sorted u P) (freeBases_admissible hu.ne' hsq hb hs) lo hi
  have ht := none (fun p hp => by
    rw [hf] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> omega)
    (by rintro _ hp _ rfl; exact residual_eighty_three_not_four hu.ne' hb hs (mem_freeBases.mp hp).1)
    (by simpa only [hf,List.length_cons,List.length_nil] using ch5)
  rw [hf] at ht
  exact (by simpa using congrArg List.length ht)

end OddPerfect.FiveThirds
