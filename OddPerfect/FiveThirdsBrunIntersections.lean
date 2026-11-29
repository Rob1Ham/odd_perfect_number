module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.Linarith

/-!
# Finite Chinese-remainder intersections in a Brun sieve

BRANCH_MAP: ROOT. Bound the eligible ordinary prime count by a convergent
reciprocal sieve, so every exact-five two-high candidate intersects a fixed
finite set of ordinary bases.

This file proves the finite intersection counts used by that argument.
-/

public section

namespace OddPerfect.FiveThirds
open Finset

/-- Naturals strictly below `X` whose residue at every prime in `D` belongs to
the corresponding set `S r`. -/
def brunIntersection (D : Finset ℕ) (S : (r : ℕ) → Finset (ZMod r)) (X : ℕ) : Finset ℕ :=
  (range X).filter fun n => ∀ r ∈ D, (n : ZMod r) ∈ S r

/-- One complete period contains exactly the product of the local class counts. -/
theorem brun_intersection_period_card (D : Finset ℕ) (S : (r : ℕ) → Finset (ZMod r))
    (hD : ∀ r ∈ D, r.Prime) :
    (brunIntersection D S (∏ r ∈ D, r)).card = ∏ r ∈ D, (S r).card := by
  classical
  let m := ∏ i : D, (i : ℕ)
  have hm : 0 < m := prod_pos fun (i : D) _ => (hD i i.property).pos
  let : NeZero m := ⟨hm.ne'⟩
  let crt := ZMod.prodEquivPi (fun i : D => (i : ℕ)) (fun {i j} hij =>
    (Nat.coprime_primes (hD i i.property) (hD j j.property)).mpr fun h => hij (Subtype.ext h))
  have coord (n : ℕ) (i : D) : crt (n : ZMod m) i = (n : ZMod (i : ℕ)) := by
    rw [map_natCast]
    rfl
  let lift (a : (i : D) → S i.val) := crt.symm fun i => (a i).val
  have lift_coord (a : (i : D) → S i.val) (i : D) :
      ((lift a).val : ZMod i.val) = (a i).val := by
    rw [← coord, ZMod.natCast_zmod_val]
    exact congrFun (crt.apply_symm_apply _) i
  let e : ↥(brunIntersection D S m) ≃ ((i : D) → S i.val) :=
    { toFun := fun n i => ⟨(n.val : ZMod i.val), (mem_filter.mp n.property).2 i i.property⟩
      invFun := fun a => ⟨(lift a).val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), fun r hr =>
        (lift_coord a ⟨r, hr⟩).symm ▸ (a ⟨r,hr⟩).property⟩⟩
      left_inv := fun n => by
        apply Subtype.ext
        change (crt.symm (fun i : D => (n.val : ZMod i.val))).val = n.val
        have h : (fun i : D => (n.val : ZMod i.val)) = crt (n.val : ZMod m) :=
          funext fun i => (coord n.val i).symm
        rw [h, crt.symm_apply_apply]
        exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp n.property).1)
      right_inv := fun a => funext fun i => Subtype.ext (lift_coord a i) }
  have eqm : m = ∏ r ∈ D, r := prod_coe_sort D id
  have eqv : (∏ i : D, (S i.val).card) = ∏ r ∈ D, (S r).card :=
    prod_coe_sort D (fun r => (S r).card)
  simpa only [Fintype.card_pi, Fintype.card_coe, eqm, eqv] using Fintype.card_congr e

private theorem brun_intersection_blocks (D : Finset ℕ) (S : (r : ℕ) → Finset (ZMod r))
    (k : ℕ) :
    let d := ∏ r ∈ D, r
    (brunIntersection D S (d * k)).card = k * (brunIntersection D S d).card := by
  classical
  let d := ∏ r ∈ D, r
  let P := fun n : ℕ => ∀ r ∈ D, (n : ZMod r) ∈ S r
  change ((range (d * k)).filter P).card = k * ((range d).filter P).card
  simp only [← Nat.count_eq_card_filter_range]
  have period (k : ℕ) : (fun n => P (d*k+n)) = P := by
    funext n
    have h (r : ℕ) (hr : r ∈ D) : ((d*k+n : ℕ) : ZMod r) = (n : ZMod r) := by
      have hd : r ∣ d := dvd_prod_of_mem (fun x : ℕ => x) hr
      rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff d r).mpr hd, zero_mul, zero_add]
    exact propext ⟨fun H r hr => (h r hr) ▸ H r hr, fun H r hr => (h r hr).symm ▸ H r hr⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.count_add, ih, Nat.succ_mul]
    congr 1
    simp only [Nat.count_eq_card_filter_range]
    congr 2
    exact period k

/-- Complete periods below and above the cutoff bound the interval count. -/
theorem brun_intersection_card_bounds (D : Finset ℕ) (S : (r : ℕ) → Finset (ZMod r))
    (hD : ∀ r ∈ D, r.Prime) (X : ℕ) :
    let d := ∏ r ∈ D, r
    let v := ∏ r ∈ D, (S r).card
    X / d * v ≤ (brunIntersection D S X).card ∧
      (brunIntersection D S X).card ≤ (X / d + 1) * v := by
  dsimp only
  let d := ∏ r ∈ D, r
  have hd : 0 < d := prod_pos fun r hr => (hD r hr).pos
  have low : d * (X / d) ≤ X := Nat.mul_div_le X d
  have high : X ≤ d * (X / d + 1) := by
    have := Nat.mod_lt X hd
    have := Nat.mod_add_div X d
    rw [Nat.mul_add]
    omega
  have mono (a b : ℕ) (h : a ≤ b) :
      (brunIntersection D S a).card ≤ (brunIntersection D S b).card :=
    card_le_card (filter_subset_filter _ (range_mono h))
  have blocks (n : ℕ) : (brunIntersection D S (d * n)).card = n * (∏ r ∈ D, (S r).card) :=
    (brun_intersection_blocks D S n).trans (congrArg (n * ·) (brun_intersection_period_card D S hD))
  exact ⟨(blocks _).symm ▸ mono _ _ low, (blocks _).symm ▸ mono _ _ high⟩

/-- The absolute error in the real-valued density formula is at most one
period's number of accepted classes. -/
theorem brun_intersection_card_error (D : Finset ℕ) (S : (r : ℕ) → Finset (ZMod r))
    (hD : ∀ r ∈ D, r.Prime) (X : ℕ) :
    let d := ∏ r ∈ D, r
    let v := ∏ r ∈ D, (S r).card
    |((brunIntersection D S X).card : ℝ) - (X : ℝ) * v / d| ≤ (v : ℝ) := by
  let d := ∏ r ∈ D, r
  let v := ∏ r ∈ D, (S r).card
  change |((brunIntersection D S X).card : ℝ) - (X : ℝ) * v / d| ≤ (v : ℝ)
  have hd : 0 < d := prod_pos fun r hr => (hD r hr).pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let t := X / d
  obtain ⟨lo, hi⟩ := brun_intersection_card_bounds D S hD X
  have low : (t:ℝ) * v ≤ (brunIntersection D S X).card := by exact_mod_cast lo
  have high : ((brunIntersection D S X).card:ℝ) ≤ ((t:ℝ)+1) * v := by exact_mod_cast hi
  have left : d*t ≤ X := Nat.mul_div_le X d
  have right : X ≤ d*(t+1) := by
    have := Nat.mod_lt X hd
    have := Nat.mod_add_div X d
    dsimp [t]
    rw [Nat.mul_add]
    omega
  have left' : (t:ℝ) ≤ (X:ℝ)/d := (le_div_iff₀ hd').mpr (by
    rw [mul_comm]; exact_mod_cast left)
  have right' : (X:ℝ)/d ≤ (t:ℝ)+1 := (div_le_iff₀ hd').mpr (by
    rw [mul_comm]; exact_mod_cast right)
  have a := mul_le_mul_of_nonneg_right left' (Nat.cast_nonneg (α := ℝ) v)
  have b := mul_le_mul_of_nonneg_right right' (Nat.cast_nonneg (α := ℝ) v)
  rw [abs_le, mul_div_right_comm]
  constructor <;> linarith

end OddPerfect.FiveThirds
