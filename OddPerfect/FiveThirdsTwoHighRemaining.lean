module

public import OddPerfect.FiveThirdsHigherThirteenClosure
public import OddPerfect.FiveThirdsOneSixtyFive
public import OddPerfect.FiveThirdsUnitLengths

/-!
# The two possible fourth-power primes when the Euler component is 5

BRANCH_MAP: ROOT. Combine the exclusions with the exponent-length unit
condition to reduce the full five-thirds two-high family to 3 and a single
split prime supplying 5.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

/-- A five-thirds candidate with at most two prime fourth powers has a fixed
first high prime and a split supplier. The length at 3 avoids 5, and 11 is
absent regardless of the exponents at the other primes. -/
theorem five_thirds_two_high_remaining {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1)
    (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) :
    4≤N.factorization 3 ∧ ¬11∣N ∧ ¬5∣N.factorization 3+1 ∧
      ∃ p∈N.primeFactors, p%15=1 ∧ 5∣N.factorization p+1 ∧
        (ordCompl[3] (N.factorization p+1))%3=2 ∧
        (N.primeFactors.filter fun q => 4≤N.factorization q)={3,p} := by
  have h3 := exact_five_two_high_requires_three_fourth ho hN h5 cap
  have dvd_of_pos (r : ℕ) (pos : 0<N.factorization r) : r∣N :=
    Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr (by change N.factorization r≠0; omega))
  have hd5 := dvd_of_pos 5 (by omega)
  have hd3 := dvd_of_pos 3 (by omega)
  have h15 : 15∣N := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hd3 hd5
  refine ⟨h3,?_,?_,two_high_split_supplier_of_exact_five ho hN h5 h3 cap⟩
  · intro h11
    have hd : 165∣N := (by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd h15 h11
    have count := one_sixty_five_three_fourth_powers ho hN hd
    omega
  · intro len
    have count := five_dividing_three_length_three_fourth_powers ho hN hd5 len
    omega

end OddPerfect.FiveThirds
