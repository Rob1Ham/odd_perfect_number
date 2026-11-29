module

public import OddPerfect.FiveThirdsSparseClosure
public import OddPerfect.FiveThirdsSparseSupplierCertificate

/-!
# Four prime fourth powers in the five-thirds case

Rule out at most two additional high exponents in the exact 5, 3², 13² case,
for every exponent at 61.
-/

public section

namespace OddPerfect.FiveThirds

open Finset

/-- For every exponent at 61, five-thirds candidates have three further prime fourth powers. -/
theorem five_thirds_forces_three_further_high {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    3≤(N.primeFactors.filter fun p => p∉({3,5,13,61}:Finset ℕ) ∧ 4≤N.factorization p).card := by
  change 3≤(variableExtraHigh N).card
  by_contra! cap
  obtain ⟨p,k,S,pmax,kmax,_⟩ := sparse_bounded_supplier (N:=N) ⟨ho,hN,h5,h3,h13⟩ (Nat.le_of_lt_succ cap)
  exact sparse_small_supplier_impossible S.hp ((by decide : 23≤29).trans S.pmin) pmax S.p5 S.p61
    S.kp S.kmin kmax S.k61 S.ne S.block

/-- Counting 61, at least four distinct prime fourth powers divide every odd
perfect number with exact components 5, 3² and 13². -/
theorem five_thirds_forces_four_high {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    4≤(N.primeFactors.filter fun p => 4≤N.factorization p).card :=
  sparse_include_sixty_one (n:=3) ⟨ho,hN,h5,h3,h13⟩ (five_thirds_forces_three_further_high ho hN h5 h3 h13)

end OddPerfect.FiveThirds
