module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# The even truncation of finite sieve inclusion–exclusion

BRANCH_MAP: ROOT. Closure argument: Bound the eligible ordinary prime count
by a convergent reciprocal sieve, so every exact-five two-high candidate
intersects a fixed finite set of ordinary bases. This module proves the
finite alternating upper bound for arbitrary bad-label tests.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

private theorem truncated_subset_weight {ι : Type*} (T : Finset ι) (k : ℕ) :
    (∑ D ∈ T.powerset with D.card≤k,(-1:ℤ)^D.card) =
      ∑ j∈range (k+1),(-1:ℤ)^j*T.card.choose j := by
  classical
  let P := T.powerset.filter fun D => D.card≤k
  have toRange (D : Finset ι) (hD : D∈P) : D.card∈range (k+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2)
  calc
    _ = ∑ j∈range (k+1), ∑ D∈P with D.card=j,(-1:ℤ)^D.card :=
      (sum_fiberwise_of_maps_to toRange (fun D => (-1:ℤ)^D.card)).symm
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      have le : j≤k := Nat.le_of_lt_succ (mem_range.mp hj)
      have eq : P.filter (fun D => D.card=j) = T.powersetCard j := by
        ext D
        simp only [P,mem_filter,mem_powerset,mem_powersetCard]
        grind
      rw [eq]
      calc
        _ = ∑ _D∈T.powersetCard j,(-1:ℤ)^j := sum_congr rfl (fun _ hD => by rw [(mem_powersetCard.mp hD).2])
        _ = _ := by simp [card_powersetCard,mul_comm]

/-- Upper Bonferroni inequality. An item survives exactly when none of the
labels mark it bad. With even truncation order k, signed intersections over
at most k labels give an upper bound on the number of survivors. -/
theorem finite_bonferroni_upper {α ι : Type*} (X : Finset α) (I : Finset ι)
    (bad : α → ι → Prop) [∀ x i, Decidable (bad x i)] {k : ℕ} (even : Even k) :
    ((X.filter fun x => ∀ i∈I, ¬ bad x i).card : ℤ) ≤
      ∑ D ∈ I.powerset with D.card≤k,
        (-1:ℤ)^D.card*((X.filter fun x => ∀ i∈D,bad x i).card : ℤ) := by
  classical
  let P := I.powerset.filter fun D => D.card≤k
  calc
    _ = ∑ x∈X, if ∀ i∈I,¬bad x i then (1:ℤ) else 0 := by rw [←sum_filter]; simp
    _ ≤ ∑ x∈X, ∑ D∈P, if ∀ i∈D,bad x i then (-1:ℤ)^D.card else 0 := by
      apply sum_le_sum
      intro x _
      let T := I.filter (bad x)
      have labels : P.filter (fun D => ∀ i∈D,bad x i) = T.powerset.filter (fun D => D.card≤k) := by
        ext D
        simp only [P,T,mem_filter,mem_powerset,subset_iff]
        grind
      rw [←sum_filter,labels]
      by_cases none : ∀ i∈I, ¬bad x i
      · have empty : T=∅ := filter_eq_empty_iff.mpr none
        rw [ite_eq_left none,empty,powerset_empty]
        have all : ({∅} : Finset (Finset ι)).filter (fun D => D.card≤k)={∅} :=
          filter_eq_self.mpr (fun D h => by have eq := mem_singleton.mp h; simp [eq])
        rw [all,sum_singleton]
        simp
      · have nonempty : T.Nonempty := by
          push Not at none
          obtain ⟨i,im,b⟩ := none
          exact ⟨i,mem_filter.mpr ⟨im,b⟩⟩
        rw [ite_eq_right none,truncated_subset_weight]
        obtain ⟨n,card⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr nonempty).ne'
        rw [card,Int.alternating_sum_range_choose_eq_choose,even.neg_one_pow,one_mul]
        positivity
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro D _
      rw [←sum_filter]
      simp [mul_comm]

end OddPerfect.FiveThirds
