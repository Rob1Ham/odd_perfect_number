module

public import OddPerfect.PerfectOutputTree
public import OddPerfect.PerfectMordellSmooth
public import OddPerfect.PerfectBoundedRank
public import OddPerfect.PerfectSmoothSquareRank
import all OddPerfect.PerfectSmoothSquareRank

/-!
# A pointwise Mordell reduction for odd perfect numbers

BRANCH_MAP: ROOT. Reduce finiteness at fixed numbers of high and split-square
primes to finiteness on each fixed Mordell curve, without a uniform bound over
coefficients.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

private def ordinaryBases (N : ℕ) := N.primeFactors.filter fun q => N.factorization q=2

private def highBases (N : ℕ) := N.primeFactors.filter fun q => 4≤N.factorization q

private def quadOutputs (q : ℕ) := (q^2+q+1).primeFactors

private theorem square_support_cover {N : ℕ} (odd : Odd N) (perf : N.Perfect) :
    ∃ a ∈ N.primeFactors,
      N.primeFactors⊆insert a (highBases N ∪ ordinaryBases N) ∧
      (ordinaryBases N).biUnion quadOutputs ⊆ insert 3 (insert a (highBases N ∪ squareSourcesOne N)) := by
  obtain ⟨a,am,_,_,ev⟩ := euler_exponents odd perf
  have shape (r : ℕ) (hr : r∈N.primeFactors) (ne : r≠a) :
      4≤N.factorization r ∨ N.factorization r=2 := by
    have ep := (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd perf.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    obtain ⟨j,hj⟩ := ev r ne
    omega
  refine ⟨a,am,?_,?_⟩
  · intro r hr
    by_cases eq : r=a
    · exact mem_insert.mpr (Or.inl eq)
    apply mem_insert_of_mem
    rcases shape r hr eq with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)
  intro r hr
  obtain ⟨x,hx,rx⟩ := mem_biUnion.mp hr
  obtain ⟨xm,sq⟩ := mem_filter.mp hx
  obtain ⟨rm,res⟩ := OddPerfect.square_output_support perf (Nat.prime_of_mem_primeFactors xm) sq rx
  by_cases three : r=3
  · exact mem_insert.mpr (Or.inl three)
  apply mem_insert_of_mem
  by_cases eq : r=a
  · exact mem_insert.mpr (Or.inl eq)
  apply mem_insert_of_mem
  rcases shape r rm eq with high|two
  · exact mem_union_left _ (mem_filter.mpr ⟨rm,high⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨rm,three,two⟩,res.resolve_left three⟩)

private theorem square_output_card {N h k : ℕ} (odd : Odd N) (perf : N.Perfect)
    (high : (highBases N).card≤h) (split : (squareSourcesOne N).card≤k) :
    ((ordinaryBases N).biUnion quadOutputs).card≤h+k+2 := by
  obtain ⟨a,_,_,out⟩ := square_support_cover odd perf
  have := card_le_card out
  have := card_insert_le 3 (insert a (highBases N ∪ squareSourcesOne N))
  have := card_insert_le a (highBases N ∪ squareSourcesOne N)
  have := card_union_le (highBases N) (squareSourcesOne N)
  omega

/-- Only pointwise finiteness of the inputs with prescribed output primes
is assumed. No bound uniform in the actual primes of the support is required. -/
theorem finite_bounded_split_of_pointwise_smooth (h k : ℕ)
    (smooth : ∀ U : Finset ℕ, ∃ F : Finset ℕ, ∀ x : ℕ,
      (x^2+x+1).primeFactors⊆U → x∈F) :
    Set.Finite {N : ℕ | Odd N ∧ N.Perfect ∧ (squareSourcesOne N).card≤k ∧
      (N.primeFactors.filter fun x => 4≤N.factorization x).card≤h} := by
  let A := {N : ℕ // Odd N ∧ N.Perfect ∧ (squareSourcesOne N).card≤k ∧ (highBases N).card≤h}
  let T := fun a : A => ordinaryBases a.val
  have initial (j : ℕ) : ∃ B : ℕ, ∀ a : A, j≤(T a).card →
      j≤((T a).filter (·≤B)).card := by
    obtain ⟨B,b⟩ := bounded_rank_square_divisors h j
    refine ⟨B,fun a size => ?_⟩
    simpa only [T,ordinaryBases,filter_filter] using b a.val a.property.1 a.property.2.1 a.property.2.2.2 size
  have limit (a : A) : ((T a).biUnion quadOutputs).card≤h+k+2 :=
    square_output_card a.property.1 a.property.2.1 a.property.2.2.2 a.property.2.2.1
  obtain ⟨C,cap⟩ := OddPerfect.bounded_input_card_of_bounded_outputs T quadOutputs (h+k+2) initial smooth limit
  let R := h+C+1
  apply (Set.finite_le_nat ((max 1 (productLabelBound (2*R) (2*R) 1))^R)).subset
  rintro N ⟨odd,perf,split,high⟩
  apply le_of_bounded_prime_count odd perf
  have hc := cap ⟨N,odd,perf,split,high⟩
  change (ordinaryBases N).card≤C at hc
  change (highBases N).card≤h at high
  obtain ⟨a,_,cover,_⟩ := square_support_cover odd perf
  have := card_le_card cover
  have := card_insert_le a (highBases N ∪ ordinaryBases N)
  have := card_union_le (highBases N) (ordinaryBases N)
  dsimp [R]
  omega

/-- Finiteness at bounded high-component count and bounded split-square
count follows from a height bound on each individual integral Mordell curve
of the displayed shape. Each bound may depend arbitrarily on its coefficient. -/
theorem finite_bounded_split_of_pointwise_mordell (h k : ℕ)
    (curves : ∀ c : ℕ, 0<c → ∃ D : ℕ, ∀ X Y : ℕ, Y^2+48*c^2=X^3 → Y≤D) :
    Set.Finite {N : ℕ | Odd N ∧ N.Perfect ∧ (squareSourcesOne N).card≤k ∧
      (N.primeFactors.filter fun x => 4≤N.factorization x).card≤h} :=
  finite_bounded_split_of_pointwise_smooth h k (OddPerfect.quadratic_sources_finite_of_mordell curves)

/-- A bounded exponent at three suffices for the same conditional finiteness. -/
theorem finite_bounded_three_of_pointwise_mordell (h E : ℕ)
    (curves : ∀ c : ℕ, 0<c → ∃ D : ℕ, ∀ X Y : ℕ, Y^2+48*c^2=X^3 → Y≤D) :
    Set.Finite {N : ℕ | Odd N ∧ N.Perfect ∧ N.factorization 3≤E ∧
      (N.primeFactors.filter fun x => 4≤N.factorization x).card≤h} := by
  apply (finite_bounded_split_of_pointwise_mordell h E curves).subset
  rintro N ⟨odd,perf,three,high⟩
  exact ⟨odd,perf,(squareSourcesOne_card_le_three_exponent perf).trans three,high⟩

end OddPerfect.FiveThirds
