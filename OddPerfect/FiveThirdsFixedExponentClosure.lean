module

public import OddPerfect.FiveThirdsFixedRank
public import OddPerfect.FiveThirdsPureSquareBound
public import OddPerfect.Dickson

/-!
# A computable bound and an exact finite test for each exponent at three

BRANCH_MAP: ROOT. Closure argument: bound every actual two-high candidate of
fixed E by a computable function of E, allowing unrestricted p,F and square support.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

/-- Every exact-five candidate with at most two prime fourth powers has bounded
support once the exponent at three is fixed. -/
theorem five_thirds_fixed_exponent_rank {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1)
    (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) :
    N.primeFactors.card≤3*N.factorization 3+N.factorization 3/4 := by
  obtain ⟨p,c⟩ := exists_five_thirds_supplier_chain ho hN h5 cap
  exact c.rank_of_pure_square_bound (fun _ _ hp lo hm dv eq => c.pure_square_exponent_bounds hp lo hm dv eq)

/-- The explicit Dickson size bound evaluated at the support ceiling for E. -/
@[expose] def fixedThreeSizeBound (E : ℕ) : ℕ :=
  let k := 3*E+E/4
  (max 1 (productLabelBound (2*k) (2*k) 1))^k

theorem five_thirds_fixed_exponent_size {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1)
    (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) :
    N≤fixedThreeSizeBound (N.factorization 3) :=
  le_of_bounded_prime_count ho hN (five_thirds_fixed_exponent_rank ho hN h5 cap)

/-- Enumerate the exact-five, two-high family at the exponent E, using only
finite integer arithmetic. The rank-to-size bound can be extremely large. -/
@[expose] def fixedThreeCandidates (E : ℕ) : Finset ℕ :=
  (range (fixedThreeSizeBound E+1)).filter fun N =>
    Odd N ∧ N.Perfect ∧ N.factorization 5=1 ∧ N.factorization 3=E ∧
      (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2

/-- The finite test is sound and complete for the fixed-E slice. -/
theorem mem_fixedThreeCandidates_iff {N E : ℕ} :
    N∈fixedThreeCandidates E ↔ Odd N ∧ N.Perfect ∧ N.factorization 5=1 ∧ N.factorization 3=E ∧
      (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2 := by
  constructor
  · exact fun mem => (mem_filter.mp mem).2
  · rintro ⟨ho,hN,h5,rfl,cap⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (five_thirds_fixed_exponent_size ho hN h5 cap)),
      ho,hN,h5,rfl,cap⟩

/-- At each input E a finite computation decides the existence question in
this slice of the cap-two family. -/
@[expose] def fixedThreeExists (E : ℕ) : Bool := decide ((fixedThreeCandidates E).Nonempty)

theorem fixedThreeExists_iff (E : ℕ) :
    fixedThreeExists E=true ↔ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ N.factorization 5=1 ∧ N.factorization 3=E ∧
      (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2 := by
  rw [fixedThreeExists,decide_eq_true_iff]
  exact ⟨fun ⟨N,hm⟩ => ⟨N,mem_fixedThreeCandidates_iff.mp hm⟩,
    fun ⟨N,h⟩ => ⟨N,mem_fixedThreeCandidates_iff.mpr h⟩⟩

end OddPerfect.FiveThirds
