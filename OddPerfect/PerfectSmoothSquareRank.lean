module

public import OddPerfect.OchemRao
public import OddPerfect.Dickson
import OddPerfect.SteuerwaldFree

/-!
# Uniformly smooth square-component outputs and odd perfect numbers

BRANCH_MAP: ROOT. Closure argument: Reduce bounded size for every odd perfect
number with bounded exponent at three and bounded number of prime fourth
powers, including numbers coprime to three, to one explicit uniform bound for
smooth values of x²+x+1.
-/

public section
namespace OddPerfect
open Finset ArithmeticFunction

/-- A uniform bound on the number of distinct prime inputs whose values
x²+x+1 have every prime factor in a prescribed set of at most s primes.
The bound C is independent of the sizes of the primes in the set. -/
def SmoothSquareCountBound (s C : ℕ) : Prop :=
  ∀ S X : Finset ℕ, S.card≤s → (∀ r∈S,r.Prime) →
    (∀ x∈X,x.Prime ∧ (x^2+x+1).primeFactors⊆S) → X.card≤C

private theorem square_output_sigma {N x : ℕ} (xp : x.Prime) (sq : N.factorization x=2) :
    sigma 1 (x^N.factorization x)=x^2+x+1 := by
  rw [sq,sigma_one_apply_prime_pow xp]
  simp [sum_range_succ,add_assoc,add_comm,add_left_comm]

private theorem square_output_support {N x r : ℕ} (perfect : N.Perfect)
    (xp : x.Prime) (sq : N.factorization x=2) (hr : r∈(x^2+x+1).primeFactors) :
    r∈N.primeFactors ∧ (r=3 ∨ r%3=1) := by
  obtain ⟨rp,dv,_⟩ := Nat.mem_primeFactors.mp hr
  have mod := prime_dvd_sq_add_self_add_one rp dv
  have ro : Odd r := rp.odd_of_ne_two (by rcases mod with eq|one <;> omega)
  refine ⟨Nat.mem_primeFactors.mpr ⟨rp,?_,perfect.2.ne'⟩,mod⟩
  apply dvd_perfect_of_exact_prime_pow perfect xp (Nat.ordProj_dvd N x) _ rp ro
  · rwa [←sigma_one_apply,square_output_sigma xp sq]
  · rw [xp.pow_dvd_iff_le_factorization perfect.2.ne']
    omega

private theorem count_squares_hitting_split {N : ℕ} (perfect : N.Perfect) (X : Finset ℕ)
    (mem : ∀ x∈X,x∈N.primeFactors ∧ N.factorization x=2)
    (hit : ∀ x∈X,∃ r∈squareSourcesOne N,r∣x^2+x+1) :
    X.card≤2*(squareSourcesOne N).card := by
  classical
  choose! f fmem fdvd using hit
  apply card_le_mul_card_image_of_maps_to fmem
  intro r hr
  obtain ⟨rs,res⟩ := mem_filter.mp hr
  obtain ⟨rm,_,sq⟩ := mem_filter.mp rs
  have rp := Nat.prime_of_mem_primeFactors rm
  have ro : Odd r := rp.odd_of_ne_two (by omega)
  have bound := card_le_factorization_of_sigma_sources perfect ro rp (X.filter fun x => f x=r)
    (fun x hx => (mem x (mem_filter.mp hx).1).1) (by
      intro x hx
      obtain ⟨xm,eq⟩ := mem_filter.mp hx
      obtain ⟨xs,v⟩ := mem x xm
      rw [square_output_sigma (Nat.prime_of_mem_primeFactors xs) v,←eq]
      exact fdvd x xm)
  rwa [sq] at bound

/-- A bound for smooth quadratic values on sets of at most h+2 primes
controls the rank of every odd perfect number with at most h prime fourth
powers. Each exact-square prime congruent to one modulo three can receive
outputs from at most two distinct square components. -/
theorem rank_le_of_smooth_square_count {N h C : ℕ} (odd : Odd N) (perfect : N.Perfect)
    (high : (N.primeFactors.filter fun r => 4≤N.factorization r).card≤h)
    (smooth : SmoothSquareCountBound (h+2) C) :
    N.primeFactors.card≤h+1+2*(squareSourcesOne N).card+C := by
  classical
  obtain ⟨a,am,_,_,ev⟩ := euler_exponents odd perfect
  let H := N.primeFactors.filter fun r => 4≤N.factorization r
  let Q := N.primeFactors.filter fun r => N.factorization r=2
  let S := insert 3 (insert a H)
  let hits (x : ℕ) := ∃ r∈squareSourcesOne N,r∣x^2+x+1
  let V := Q.filter hits
  let W := Q.filter fun x => ¬hits x
  have apart {r : ℕ} (rm : r∈N.primeFactors) (ra : r≠a) :
      N.factorization r=2 ∨ 4≤N.factorization r := by
    obtain ⟨k,hk⟩ := ev r ra
    have pos := (Nat.prime_of_mem_primeFactors rm).factorization_pos_of_dvd perfect.2.ne'
      (Nat.dvd_of_mem_primeFactors rm)
    omega
  have sc : S.card≤h+2 := by
    have := card_insert_le 3 (insert a H)
    have := card_insert_le a H
    change H.card≤h at high
    dsimp [S]
    omega
  have primes (r : ℕ) (hr : r∈S) : r.Prime := by
    rcases mem_insert.mp hr with rfl|ha
    · exact Nat.prime_three
    rcases mem_insert.mp ha with rfl|hH
    · exact Nat.prime_of_mem_primeFactors am
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp hH).1
  have remainder : W.card≤C := by
    apply smooth S W sc primes
    intro x hx
    obtain ⟨xm,no⟩ := mem_filter.mp hx
    obtain ⟨xs,sq⟩ := mem_filter.mp xm
    have xp := Nat.prime_of_mem_primeFactors xs
    refine ⟨xp,?_⟩
    intro r hr
    obtain ⟨rm,mod⟩ := square_output_support perfect xp sq hr
    by_cases r3 : r=3
    · exact mem_insert.mpr (Or.inl r3)
    apply mem_insert_of_mem
    by_cases ra : r=a
    · exact mem_insert.mpr (Or.inl ra)
    apply mem_insert_of_mem
    rcases apart rm ra with vs|large
    · exfalso
      have target : r∈squareSourcesOne N :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨rm,r3,vs⟩,mod.resolve_left r3⟩
      exact no ⟨r,target,Nat.dvd_of_mem_primeFactors hr⟩
    exact mem_filter.mpr ⟨rm,large⟩
  have mixed : V.card≤2*(squareSourcesOne N).card := count_squares_hitting_split perfect V
    (fun x hx => mem_filter.mp (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2)
  have sum : V.card+W.card=Q.card := card_filter_add_card_filter_not _
  have cover : N.primeFactors⊆insert a (H∪Q) := by
    intro r hr
    by_cases ra : r=a
    · exact mem_insert.mpr (Or.inl ra)
    apply mem_insert_of_mem
    rcases apart hr ra with sq|large
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,sq⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hr,large⟩)
  have := card_le_card cover
  have := card_insert_le a (H∪Q)
  have := card_union_le H Q
  change H.card≤h at high
  omega

/-- Given bounds on the number of prime fourth powers and on v₃(N), the
smooth-value estimate yields a uniform explicit number-theoretic size bound. -/
theorem size_le_of_smooth_square_count {N h E C : ℕ} (odd : Odd N) (perfect : N.Perfect)
    (high : (N.primeFactors.filter fun r => 4≤N.factorization r).card≤h)
    (three : N.factorization 3≤E) (smooth : SmoothSquareCountBound (h+2) C) :
    let k := h+1+2*E+C
    N≤(max 1 (productLabelBound (2*k) (2*k) 1))^k := by
  apply le_of_bounded_prime_count odd perfect
  have rank := rank_le_of_smooth_square_count odd perfect high smooth
  have split := squareSourcesOne_card_le_three_exponent perfect
  omega

/-- The same conditional rank bound when three does not divide the number. -/
theorem three_free_rank_le_of_smooth_square_count {N h C : ℕ} (odd : Odd N) (perfect : N.Perfect)
    (high : (N.primeFactors.filter fun r => 4≤N.factorization r).card≤h)
    (free : ¬3∣N) (smooth : SmoothSquareCountBound (h+2) C) :
    N.primeFactors.card≤h+1+C := by
  have rank := rank_le_of_smooth_square_count odd perfect high smooth
  have split := squareSourcesOne_card_le_three_exponent perfect
  rw [Nat.factorization_eq_zero_of_not_dvd free] at split
  omega

/-- The set of all candidates at bounded v₃ and bounded number of high
components is finite under the same uniform estimate. -/
theorem finite_of_smooth_square_count (h E C : ℕ) (smooth : SmoothSquareCountBound (h+2) C) :
    Set.Finite {N : ℕ | Odd N ∧ N.Perfect ∧ N.factorization 3≤E ∧
      (N.primeFactors.filter fun r => 4≤N.factorization r).card≤h} := by
  let k := h+1+2*E+C
  apply (Set.finite_le_nat ((max 1 (productLabelBound (2*k) (2*k) 1))^k)).subset
  rintro N ⟨odd,perfect,three,high⟩
  exact size_le_of_smooth_square_count odd perfect high three smooth

end OddPerfect
