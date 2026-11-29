module
public import OddPerfect.FiveThirdsHigherThirteenShape
public import OddPerfect.FiveThirdsHigherThirteenBounds
public import OddPerfect.FiveThirdsHigherThirteenFinite
public import OddPerfect.FiveThirdsSparseFourHigh
import all OddPerfect.FiveThirdsSixtyOneFourLarge

/-!
# Three fourth powers from just the components at 5 and 3

BRANCH_MAP: ROOT. Closure argument: rule out every odd perfect number with
exact 5 and 3² and fewer than three distinct prime fourth powers, without a
condition on the exponent at 13.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

/-- At any exponent of 13, at least three distinct prime fourth powers are necessary. -/
theorem exact_five_three_squared_forces_three_high {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) :
    3 ≤ (N.primeFactors.filter fun q => 4≤N.factorization q).card := by
  by_cases two : N.factorization 13=2
  · exact (by decide : 3≤4).trans (five_thirds_forces_four_high ho hN h5 h3 two)
  have m := target hN Nat.prime_three h3 (by decide : Nat.Prime 13) (by decide) (by decide)
  have positive := (by decide : Nat.Prime 13).factorization_pos_of_dvd hN.2.ne' (Nat.dvd_of_mem_primeFactors m)
  have even := Nat.even_iff.mp (even_away_five ho hN h5 (by decide : 13≠5))
  have high : 4≤N.factorization 13 := by omega
  by_contra! cap
  obtain ⟨p,r,s⟩ := exists_higher_thirteen_split ho hN h5 h3 high (by omega)
  apply higher_thirteen_finite_impossible s.pPrime s.p15 s.rPrime s.r3 s.r13 s.pG _ s.block
  by_contra! large
  obtain ⟨pb,rb,excluded⟩ := large
  have gap := higher_thirteen_index_gap (p:=p) (r:=r) (by omega) (by omega)
    (higherInert N) (higherExceptional N r) s.exceptional_card
    (fun _ hx => (s.square hx).2.1) (fun x hx he => by
      have sq := s.square hx
      have hdiv := (mem_filter.mp he).2
      by_contra! small
      exact excluded x sq.1 sq.2.1 (by omega) sq.2.2.1 hdiv) (fun _ hx hn => s.grid hx hn)
  exact (not_lt_of_ge s.index.le) gap

/-- With at most two prime fourth powers, a five-thirds witness requires at least 3⁴. -/
theorem exact_five_two_high_requires_three_fourth {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) :
    4≤N.factorization 3 := by
  have m := target hN (by decide : Nat.Prime 5) h5 Nat.prime_three (by decide) (by decide)
  have positive := Nat.prime_three.factorization_pos_of_dvd hN.2.ne' (Nat.dvd_of_mem_primeFactors m)
  have even := Nat.even_iff.mp (even_away_five ho hN h5 (by decide : 3≠5))
  have ne : N.factorization 3≠2 := fun eqn => (by omega : ¬3≤(N.primeFactors.filter fun q => 4≤N.factorization q).card)
    (exact_five_three_squared_forces_three_high ho hN h5 eqn)
  omega

end OddPerfect.FiveThirds
