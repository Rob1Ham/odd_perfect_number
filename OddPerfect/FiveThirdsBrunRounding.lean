module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Total rounding error for truncated finite intersections

BRANCH_MAP: ROOT. Bound the eligible ordinary prime count by a convergent
reciprocal sieve, so every exact-five two-high candidate intersects a fixed
finite set of ordinary bases.

Products of distinct primes recover their indexing sets via prime factorization.
Truncated intersections therefore use at most one term per modulus through z^k.
-/

public section

namespace OddPerfect.FiveThirds
open Finset

/-- Different subsets of prime moduli give different products, including the
empty subset, whose product is one. -/
theorem brun_modulus_injOn (I : Finset ℕ) (hp : ∀ r ∈ I, r.Prime) :
    Set.InjOn (fun D : Finset ℕ => ∏ r ∈ D, r) (I.powerset : Set (Finset ℕ)) := by
  intro D hD E hE h
  have recover (s : Finset ℕ) (hs : s∈I.powerset) : (∏ r ∈ s, r).primeFactors = s :=
    Nat.primeFactors_prod fun r hr => hp r (mem_powerset.mp hs hr)
  exact (recover D hD).symm.trans ((congrArg Nat.primeFactors h).trans (recover E hE))

/-- The total number of classes in the retained intersections is at most the
sum of their possible moduli. -/
theorem brun_rounding_mass_le_interval (I : Finset ℕ) (w : ℕ → ℕ) {z k : ℕ}
    (hp : ∀ r ∈ I, r.Prime) (hz : 1 ≤ z) (hmax : ∀ r ∈ I, r≤z)
    (hw : ∀ r ∈ I, w r ≤ r) :
    (∑ D ∈ I.powerset.filter (fun D => D.card ≤ k), ∏ r ∈ D, w r) ≤
      ∑ d ∈ Icc 1 (z^k), d := by
  classical
  let ds := I.powerset.filter (fun D => D.card ≤ k)
  let modulus := fun D : Finset ℕ => ∏ r ∈ D, r
  have inj : Set.InjOn modulus (ds : Set (Finset ℕ)) :=
    (brun_modulus_injOn I hp).mono (fun _ h => (mem_filter.mp h).1)
  have sub : ds.image modulus ⊆ Icc 1 (z^k) := by
    intro t ht
    obtain ⟨D, hD, rfl⟩ := mem_image.mp ht
    have subD := mem_powerset.mp (mem_filter.mp hD).1
    apply mem_Icc.mpr
    constructor
    · exact prod_pos fun r hr => (hp r (subD hr)).pos
    · calc modulus D ≤ ∏ _r ∈ D, z := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun r hr =>
              hmax r (subD hr))
           _ = z^D.card := by simp
           _ ≤ z^k := Nat.pow_le_pow_right hz (mem_filter.mp hD).2
  exact sum_le_sum_of_injOn (g := id) modulus inj sub
    (fun D hD => prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun r hr =>
      hw r (mem_powerset.mp (mem_filter.mp hD).1 hr)))
    (fun _ _ _ => Nat.zero_le _)

/-- Total CRT rounding mass through level k is at most (z^k)^2. This applies to
every finite residue family, as the class count at a prime r is at most r. -/
theorem brun_rounding_mass (I : Finset ℕ) (S : (r : ℕ) → Finset (ZMod r)) {z k : ℕ}
    (hp : ∀ r ∈ I, r.Prime) (hz : 1 ≤ z) (hmax : ∀ r ∈ I, r ≤ z) :
    (∑ D ∈ I.powerset.filter (fun D => D.card ≤ k), ∏ r ∈ D, (S r).card) ≤ (z^k)^2 := by
  have hw (r : ℕ) (hr : r∈I) : (S r).card ≤ r := by
    let : NeZero r := ⟨(hp r hr).ne_zero⟩
    simpa [ZMod.card] using (S r).card_le_univ
  apply (brun_rounding_mass_le_interval I (fun r => (S r).card) hp hz hmax hw).trans
  calc (∑ d ∈ Icc 1 (z^k), d) ≤ ∑ _d ∈ Icc 1 (z^k), z^k :=
         sum_le_sum fun _ hd => (mem_Icc.mp hd).2
       _ = (z^k)^2 := by simp [Nat.card_Icc, pow_two]

end OddPerfect.FiveThirds
