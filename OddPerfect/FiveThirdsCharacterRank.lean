module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Square products among residuals on a small prime support

BRANCH_MAP: A1. For each subset of the residuals, record the primes whose
total valuations are odd. When there are more residuals than available primes,
two different subsets have the same record. Their symmetric difference gives
a nonempty square product, including when the residuals have common factors.
-/

public section
namespace OddPerfect.FiveThirds.CharacterRank
open Finset
open scoped symmDiff

private theorem even_sum_symmDiff {ι : Type*} [DecidableEq ι]
    (A B : Finset ι) (g : ι → ℕ) (same : A.sum g % 2 = B.sum g % 2) :
    Even ((A ∆ B).sum g) := by
  have disjoint : Disjoint (A \ B) (B \ A) := by
    exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  change (∑ i ∈ A, g i) % 2 = (∑ i ∈ B, g i) % 2 at same
  have left := sum_inter_add_sum_sdiff A B g
  have right := sum_inter_add_sum_sdiff B A g
  rw [inter_comm B A] at right
  rw [Finset.symmDiff_def, sum_union disjoint, Nat.even_iff]
  omega

/-- More indices than available prime factors force a nonempty square subproduct. -/
theorem exists_nonempty_square_subproduct {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (f : ι → ℕ) (P : Finset ℕ)
    (support : ∀ i ∈ I, (f i).primeFactors ⊆ P) (rank : P.card < I.card) :
    ∃ T ⊆ I, T.Nonempty ∧ IsSquare (∏ i ∈ T, f i) := by
  classical
  by_cases zero : ∃ i ∈ I, f i = 0
  · obtain ⟨i, hi, hz⟩ := zero
    exact ⟨{i}, singleton_subset_iff.mpr hi, singleton_nonempty i, by simp [hz]⟩
  have nz (i) (hi : i ∈ I) : f i ≠ 0 := fun h => zero ⟨i, hi, h⟩
  let signature (S : Finset ι) : Finset ℕ :=
    P.filter fun p => (∑ i ∈ S, (f i).factorization p) % 2 = 1
  have smaller : P.powerset.card < I.powerset.card := by
    rw [card_powerset, card_powerset]
    exact Nat.pow_lt_pow_right (by decide) rank
  have maps : Set.MapsTo signature I.powerset P.powerset := by
    intro S _
    exact mem_powerset.mpr (filter_subset _ _)
  obtain ⟨A, hA, B, hB, diff, collision⟩ := exists_ne_map_eq_of_card_lt_of_maps_to smaller maps
  have contained : A ∆ B ⊆ I :=
    symmDiff_subset_union.trans (union_subset (mem_powerset.mp hA) (mem_powerset.mp hB))
  refine ⟨A ∆ B, contained, symmDiff_nonempty.mpr diff, Nat.isSquare_iff_even_factorization.mpr ?_⟩
  intro p prime
  rw [Nat.factorization_prod_apply (fun i hi => nz i (contained hi))]
  by_cases hp : p ∈ P
  · apply even_sum_symmDiff
    have same : ((∑ i ∈ A, (f i).factorization p) % 2 = 1) ↔
        ((∑ i ∈ B, (f i).factorization p) % 2 = 1) := by
      simpa [signature, hp] using (Finset.ext_iff.mp collision p)
    omega
  · rw [Finset.sum_eq_zero (fun i hi => Nat.factorization_eq_zero_of_not_dvd
        (fun h => hp (support i (contained hi) (Nat.mem_primeFactors.mpr ⟨prime,h,nz i (contained hi)⟩))))]
    exact Even.zero

/-- Four residuals supported on at most three primes have a nonempty square subproduct. -/
theorem four_have_square_subproduct (f : Fin 4 → ℕ) (P : Finset ℕ)
    (support : ∀ i, (f i).primeFactors ⊆ P) (card : P.card ≤ 3) :
    ∃ T : Finset (Fin 4), T.Nonempty ∧ IsSquare (∏ i ∈ T, f i) := by
  obtain ⟨T, _, hw⟩ := exists_nonempty_square_subproduct univ f P (fun i _ => support i)
    (by simpa using Nat.lt_succ_of_le card)
  exact ⟨T, hw⟩

end OddPerfect.FiveThirds.CharacterRank
