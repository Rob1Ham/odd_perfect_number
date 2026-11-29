module

public import OddPerfect.PerfectLengthCapacity
public import OddPerfect.PerfectOutputTree
public import OddPerfect.PerfectBoundedRank
public import OddPerfect.PerfectQuinticRoots
public import OddPerfect.Dickson
import all OddPerfect.PerfectLengthCapacity

/-!
# Fixed recipients of unbounded prime powers

BRANCH_MAP: ROOT. Closure argument: Eliminate an infinite bounded-exception
odd-perfect family whose exponents at each fixed split prime are individually
bounded, even when these bounds grow without limit as the prime varies.

A selected component is one with exponent plus one divisible by three. Its
base can occur to a power greater than two. The integer k bounds the number
of selected bases one modulo three. At each node the finite set U of required
split recipients consumes at most the sum of its individual exponent caps.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

private theorem finite_length_family {A : Set ℕ} {h k : ℕ}
    (shape : ∀ N ∈ A, Odd N ∧ N.Perfect ∧
      (N.primeFactors \ lengthThreeComponents N).card ≤ h ∧ (splitLengthBases N).card ≤ k)
    (fibers : ∀ U : Finset ℕ, ∃ M : ℕ, ∀ N ∈ A,
      ((lengthThreeComponents N).filter (fun x => splitLengthOutputs x ⊆ U)).card ≤ M) :
    A.Finite := by
  let T (a : A) := lengthThreeComponents a.val
  have initial (j : ℕ) : ∃ B : ℕ, ∀ a : A, j ≤ (T a).card →
      j ≤ ((T a).filter (· ≤ B)).card := by
    obtain ⟨B,b⟩ := bounded_rank_length_three_components h j
    exact ⟨B,fun a size => b a.val (shape _ a.property).1 (shape _ a.property).2.1
      (T a) (Subset.rfl) (shape _ a.property).2.2.1 size⟩
  have localCap (U : Finset ℕ) : ∃ M : ℕ, ∀ a : A,
      ((T a).filter (fun x => splitLengthOutputs x ⊆ U)).card ≤ M := by
    obtain ⟨M,b⟩ := fibers U
    exact ⟨M,fun a => b _ a.property⟩
  have outputs (a : A) : ((T a).biUnion splitLengthOutputs).card ≤ h+k :=
    (splitLengthOutputs_biUnion_card_le (shape _ a.property).2.1).trans
      (Nat.add_le_add (shape _ a.property).2.2.1 (shape _ a.property).2.2.2)
  obtain ⟨C,b⟩ := OddPerfect.bounded_input_card_of_fiber_cap T splitLengthOutputs (h+k)
    initial localCap outputs
  apply (OddPerfect.dickson_finite (h+C)).subset
  intro N hn
  obtain ⟨odd,perf,exc,_⟩ := shape N hn
  refine ⟨odd,perf,?_⟩
  have count := card_sdiff_add_card_eq_card (filter_subset _ _ :
    lengthThreeComponents N ⊆ N.primeFactors)
  have selected : (lengthThreeComponents N).card ≤ C := b ⟨N,hn⟩
  rw [← count]
  exact Nat.add_le_add exc selected

/-- With bounded counts of exceptions and selected split bases, pointwise
bounds on the valuations at split primes are sufficient for finiteness. -/
theorem finite_length_family_of_local_split_bounds {A : Set ℕ} {h k : ℕ}
    (shape : ∀ N ∈ A, Odd N ∧ N.Perfect ∧
      (N.primeFactors \ lengthThreeComponents N).card ≤ h ∧ (splitLengthBases N).card ≤ k)
    (loc : ∀ r : ℕ, r.Prime → r%3=1 → ∃ e : ℕ, ∀ N ∈ A, N.factorization r ≤ e) :
    A.Finite := by
  classical
  choose! f bound using loc
  apply finite_length_family shape
  intro U
  let P := U.filter fun r => r.Prime ∧ r%3=1
  refine ⟨∑ r ∈ P, f r,fun N hn => (splitLengthOutputs_capacity (shape N hn).2.1 U).trans ?_⟩
  exact sum_le_sum fun r hr => bound r (mem_filter.mp hr).2.1 (mem_filter.mp hr).2.2 N hn

/-- If a bounded-exception family with boundedly many selected split bases
is infinite, there is one fixed prime one modulo three whose valuation is
unbounded across the family. -/
theorem infinite_length_family_unbounded_split_prime {A : Set ℕ} {h k : ℕ} (many : A.Infinite)
    (shape : ∀ N ∈ A, Odd N ∧ N.Perfect ∧
      (N.primeFactors \ lengthThreeComponents N).card ≤ h ∧ (splitLengthBases N).card ≤ k) :
    ∃ r : ℕ, r.Prime ∧ r%3=1 ∧ ∀ e : ℕ, ∃ N ∈ A, e < N.factorization r := by
  by_contra! bounded
  exact many (finite_length_family_of_local_split_bounds shape bounded)

/-- Every infinite bounded-exception family has one fixed prime, either three
or one modulo three, occurring to arbitrarily high exponents. -/
theorem infinite_length_family_fixed_prime {A : Set ℕ} {h : ℕ} (many : A.Infinite)
    (shape : ∀ N ∈ A, Odd N ∧ N.Perfect ∧
      (N.primeFactors \ lengthThreeComponents N).card ≤ h) :
    ∃ r : ℕ, r.Prime ∧ (r=3 ∨ r%3=1) ∧ ∀ e : ℕ, ∃ N ∈ A, e < N.factorization r := by
  by_cases three : ∀ e : ℕ, ∃ N ∈ A, e < N.factorization 3
  · exact ⟨3,Nat.prime_three,Or.inl rfl,three⟩
  push Not at three
  obtain ⟨E,cap⟩ := three
  have narrow (N : ℕ) (hn : N ∈ A) := (splitLengthBases_card_le_three (shape N hn).2.1).trans (cap N hn)
  obtain ⟨r,prime,split,large⟩ := infinite_length_family_unbounded_split_prime (h:=h) (k:=E)
    many (fun N hn => ⟨(shape N hn).1,(shape N hn).2.1,(shape N hn).2.2,narrow N hn⟩)
  exact ⟨r,prime,Or.inr split,large⟩

/-- Euler's factorization leaves at most the Euler prime and the high
components outside the length class. -/
theorem length_exceptions_le_high_count {N : ℕ} (odd : Odd N) (perf : N.Perfect) :
    (N.primeFactors \ lengthThreeComponents N).card ≤
      (N.primeFactors.filter fun p => 4 ≤ N.factorization p).card+1 := by
  obtain ⟨q,_,_,_,even⟩ := OddPerfect.euler_exponents odd perf
  let H := N.primeFactors.filter fun p => 4 ≤ N.factorization p
  have cover : N.primeFactors \ lengthThreeComponents N ⊆ insert q H := by
    intro p hp
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    by_cases same : p=q
    · exact mem_insert.mpr (Or.inl same)
    have pos := (Nat.prime_of_mem_primeFactors mem).factorization_pos_of_dvd perf.2.ne'
      (Nat.dvd_of_mem_primeFactors mem)
    obtain ⟨j,hj⟩ := even p same
    have ne : N.factorization p ≠ 2 := fun e => out (mem_filter.mpr ⟨mem,by rw [e]⟩)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem,by omega⟩)
  exact (card_le_card cover).trans (card_insert_le q H)

/-- In particular an infinite family with boundedly many prime fourth powers
cannot have all large exponents migrate to larger and larger prime bases. -/
theorem infinite_bounded_high_fixed_prime {A : Set ℕ} {h : ℕ} (many : A.Infinite)
    (shape : ∀ N ∈ A, Odd N ∧ N.Perfect ∧
      (N.primeFactors.filter (fun p => 4 ≤ N.factorization p)).card ≤ h) :
    ∃ r : ℕ, r.Prime ∧ (r=3 ∨ r%3=1) ∧ ∀ e : ℕ, ∃ N ∈ A, e < N.factorization r := by
  apply infinite_length_family_fixed_prime (h:=h+1) many
  intro N hn
  obtain ⟨odd,perf,high⟩ := shape N hn
  exact ⟨odd,perf,(length_exceptions_le_high_count odd perf).trans (Nat.add_le_add_right high 1)⟩

/-- Pointwise smooth-value finiteness suffices with any number of exponents
such as eight or fourteen among the selected components. -/
theorem finite_bounded_length_of_pointwise_smooth (h k : ℕ)
    (smooth : ∀ U : Finset ℕ, ∃ F : Finset ℕ, ∀ x : ℕ,
      (x^2+x+1).primeFactors ⊆ U → x∈F) :
    Set.Finite {N : ℕ | Odd N ∧ N.Perfect ∧ (N.primeFactors \ lengthThreeComponents N).card ≤ h ∧
      (splitLengthBases N).card ≤ k} := by
  apply finite_length_family (h:=h) (k:=k) (fun _ hn => hn)
  intro U
  obtain ⟨F,cover⟩ := smooth (insert 3 U)
  refine ⟨F.card,fun N _ => card_le_card ?_⟩
  intro x hx
  apply cover x
  intro r hr
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
  rcases OddPerfect.prime_dvd_sq_add_self_add_one pr dv with eq|split
  · exact mem_insert.mpr (Or.inl eq)
  · exact mem_insert_of_mem ((mem_filter.mp hx).2 (mem_filter.mpr ⟨hr,split⟩))

/-- The fixed-quintic premise gives finiteness for the full length class. -/
theorem finite_bounded_length_of_fixed_quintic (h k : ℕ)
    (points : ∀ T : Finset ℕ, (quinticAffinePoints (quinticRootField T)).Finite) :
    Set.Finite {N : ℕ | Odd N ∧ N.Perfect ∧ (N.primeFactors \ lengthThreeComponents N).card ≤ h ∧
      (splitLengthBases N).card ≤ k} :=
  finite_bounded_length_of_pointwise_smooth h k (quadratic_sources_finite_of_quintic_points points)

end OddPerfect.FiveThirds
