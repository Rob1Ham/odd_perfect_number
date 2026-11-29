module

public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Uniform input counts from pointwise finite output fibers

BRANCH_MAP: ROOT. Closure argument: Reduce finiteness at fixed numbers of high
and split-square primes to finiteness on each fixed Mordell curve, without a
uniform bound over coefficients.

Once a set of outputs is fixed, all inputs supported on it lie in a finite
set. A support with more inputs must produce a new output at one of its first
boundedly many inputs. There are only finitely many such outputs. Induction
on the number of remaining output places bounds every branch.
-/

public section
namespace OddPerfect
open Finset

/-- A family-dependent set of inputs landing in each fixed output set is
allowed. Only its cardinality needs a bound common to the family. -/
theorem bounded_input_card_of_fiber_cap {A : Type*} (T : A → Finset ℕ)
    (O : ℕ → Finset ℕ) (s : ℕ)
    (initial : ∀ k : ℕ, ∃ B : ℕ, ∀ a : A, k ≤ (T a).card →
      k ≤ ((T a).filter (· ≤ B)).card)
    (fibers : ∀ U : Finset ℕ, ∃ M : ℕ, ∀ a : A,
      ((T a).filter (fun x => O x ⊆ U)).card ≤ M)
    (outputCap : ∀ a : A, ((T a).biUnion O).card ≤ s) :
    ∃ C : ℕ, ∀ a : A, (T a).card ≤ C := by
  classical
  let outputs (a : A) := (T a).biUnion O
  have output_mem {a : A} {x y : ℕ} (hx : x ∈ T a) (hy : y ∈ O x) : y ∈ outputs a :=
    mem_biUnion.mpr ⟨x,hx,hy⟩
  have tree (n : ℕ) (U : Finset ℕ) (slots : s ≤ U.card+n) :
      ∃ C : ℕ, ∀ a : A, U ⊆ outputs a → (T a).card ≤ C := by
    induction n generalizing U with
    | zero =>
      obtain ⟨M, cap⟩ := fibers U
      refine ⟨M, ?_⟩
      intro a known
      have same : U = outputs a := eq_of_subset_of_card_le known
        ((outputCap a).trans (by simpa using slots))
      have allInputs : (T a).filter (fun x => O x ⊆ U) = T a :=
        filter_eq_self.mpr fun x hx y hy => same ▸ output_mem hx hy
      simpa only [allInputs] using cap a
    | succ n ih =>
      obtain ⟨M, cap⟩ := fibers U
      obtain ⟨B, first⟩ := initial (M+1)
      let children := (range (B+1)).biUnion O
      have child (y : ℕ) : ∃ C : ℕ, y ∉ U → ∀ a : A,
          insert y U ⊆ outputs a → (T a).card ≤ C := by
        by_cases member : y ∈ U
        · exact ⟨0, fun h => False.elim (h member)⟩
        · obtain ⟨C, hC⟩ := ih (insert y U) (by rw [card_insert_of_notMem member]; omega)
          exact ⟨C, fun _ => hC⟩
      choose C bound using child
      refine ⟨max M (children.sup C), ?_⟩
      intro a known
      by_cases small : (T a).card ≤ M
      · exact small.trans (le_max_left _ _)
      have many := first a (by omega)
      obtain ⟨x, hx, outside⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (cap a) many)
      obtain ⟨hxT, hxB⟩ := mem_filter.mp hx
      have fresh : ¬O x ⊆ U := fun h => outside (mem_filter.mpr ⟨hxT,h⟩)
      obtain ⟨y, hy, newOutput⟩ := not_subset.mp fresh
      have branch : y ∈ children := mem_biUnion.mpr ⟨x, mem_range.mpr (by omega), hy⟩
      have cap := bound y newOutput a (insert_subset (output_mem hxT hy) known)
      exact cap.trans ((le_sup (f:=C) branch).trans (le_max_right _ _))
  obtain ⟨C,hC⟩ := tree s ∅ (by simp)
  exact ⟨C, fun a => hC a (empty_subset _)⟩


/-- A common finite set of inputs at each fixed output set provides a
family-independent bound on each fiber. -/
theorem bounded_input_card_of_bounded_outputs {A : Type*} (T : A → Finset ℕ)
    (O : ℕ → Finset ℕ) (s : ℕ)
    (initial : ∀ k : ℕ, ∃ B : ℕ, ∀ a : A, k ≤ (T a).card →
      k ≤ ((T a).filter (· ≤ B)).card)
    (fibers : ∀ U : Finset ℕ, ∃ F : Finset ℕ, ∀ x : ℕ, O x ⊆ U → x ∈ F)
    (outputCap : ∀ a : A, ((T a).biUnion O).card ≤ s) :
    ∃ C : ℕ, ∀ a : A, (T a).card ≤ C := by
  apply bounded_input_card_of_fiber_cap T O s initial _ outputCap
  intro U
  obtain ⟨F, cover⟩ := fibers U
  exact ⟨F.card, fun a => card_le_card fun x hx => cover x (mem_filter.mp hx).2⟩

end OddPerfect
