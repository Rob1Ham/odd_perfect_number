module

public import OddPerfect.FiveThirdsSurplusCover
public import OddPerfect.FiveThirdsSurplusSieve

/-!
# The split-square surplus in the two-high family

BRANCH_MAP: ROOT. Closure argument: Exclude all candidates with fewer than
1,255 distinct prime divisors and all with k−2v≤570, including every exponent
E≤571, without a bound on the supplier.
-/

public section
namespace OddPerfect.FiveThirds

/-- Even when the supplier exponent is arbitrarily divisible by three after
adding one, at least 571 split squares remain beyond its two order targets
for each such factor of three. -/
theorem FiveThirdsSupplierChain.sieved_split_surplus {N p : ℕ} (c : FiveThirdsSupplierChain N p) :
    2*(N.factorization p+1).factorization 3+571≤(ordinarySplitSquares N p).card := by
  by_contra! low
  obtain ⟨S,sub,small,label,inj,den⟩ := c.surplus_cover (h:=570) (by omega)
  exact c.ordinary_index_gt.not_gt (c.sieved_surplus_index_ceiling S sub (by omega) label inj den)

/-- An unbounded supplier still leaves at least 572 factors of three,
counted with multiplicity, and 1,255 distinct prime divisors overall. -/
theorem five_thirds_two_high_sieved_bounds {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) :
    572≤N.factorization 3 ∧ 1255≤N.primeFactors.card := by
  obtain ⟨p,c⟩ := exists_five_thirds_supplier_chain ho hN h5 cap
  exact ⟨by have := c.sieved_split_surplus; have := c.three_exponent_split_identity; omega,c.sieved_rank⟩

/-- Exclude every fixed three-exponent case below 572 without evaluating
the large exhaustive decision functions. -/
theorem fixedThreeExists_eq_false_of_lt_572 {E : ℕ} (bound : E<572) : fixedThreeExists E=false := by
  apply Bool.eq_false_iff.mpr
  intro test
  obtain ⟨N,ho,hN,h5,eq,cap⟩ := (fixedThreeExists_iff E).mp test
  have := (five_thirds_two_high_sieved_bounds ho hN h5 cap).1
  omega

end OddPerfect.FiveThirds
