module

public import OddPerfect.FiveThirdsSieveAvoidance
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Ring

/-!
# The local residue counts for the ordinary-base sieve

BRANCH_MAP: ROOT. Bound the eligible ordinary prime count by a convergent
reciprocal sieve, so every exact-five two-high candidate intersects a fixed
finite set of ordinary bases.

The intersection sieve uses the zero residue at every prime. In the six
selected classes modulo 105 it also uses the two nontrivial cube roots of one.
-/

public section

namespace OddPerfect.FiveThirds
open Finset

/-- Residues to remove at prime `r`. The singleton default makes this a family
on all natural moduli and hence an input to the finite CRT intersection count. -/
def brunBadResidues (r : ℕ) : Finset (ZMod r) :=
  if h : r.Prime ∧ r%105 ∈ squareSieveResidues105 then
    let : NeZero r := ⟨h.1.ne_zero⟩
    univ.filter fun z => z*(z^2+z+1)=0
  else {0}

/-- A prime field of order one modulo three has precisely three roots of
`z(z²+z+1)`. -/
theorem brun_cubic_roots_card {r : ℕ} (hr : r.Prime) (h3 : r%3 = 1) :
    let _ : NeZero r := ⟨hr.ne_zero⟩
    ((univ : Finset (ZMod r)).filter fun z => z*(z^2+z+1)=0).card = 3 := by
  classical
  let : NeZero r := ⟨hr.ne_zero⟩
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have div : 3 ∣ Fintype.card (ZMod r)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hr]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod r)ˣ) 3 div
  let w := (u : ZMod r)
  have h0 : w ≠ 0 := u.ne_zero
  have h1 : w ≠ 1 := by
    intro h
    have h' : u = 1 := Units.ext h
    rw [h', orderOf_one] at hu
    contradiction
  have hu3 : u^3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one _
  have hw3 : w^3 = 1 := congrArg (fun a : (ZMod r)ˣ => (a : ZMod r)) hu3
  have wquad : w^2+w+1 = 0 := by
    apply (mul_eq_zero.mp (show (w-1)*(w^2+w+1)=0 by
      calc _ = w^3-1 := by ring
           _ = 0 := by rw [hw3, sub_self])).resolve_left (sub_ne_zero.mpr h1)
  have wsum : w^2+w = -1 := eq_neg_of_add_eq_zero_left wquad
  have ne : w^2 ≠ w := by
    intro eq
    apply mul_ne_zero h0 (sub_ne_zero.mpr h1)
    calc w*(w-1) = w^2-w := by ring
         _ = 0 := sub_eq_zero.mpr eq
  have factor (z : ZMod r) : (z-w)*(z-w^2)=z^2+z+1 := by
    calc _ = z^2-z*(w^2+w)+w^3 := by ring
         _ = z^2+z+1 := by rw [wsum, hw3]; ring
  have roots : ((univ : Finset (ZMod r)).filter fun z => z*(z^2+z+1)=0) =
      {0,w,w^2} := by
    ext z
    simp [← factor z, mul_eq_zero, sub_eq_zero]
  calc _ = ({0,w,w^2} : Finset (ZMod r)).card := congrArg Finset.card roots
       _ = 3 := by simp [ne.symm, (pow_ne_zero 2 h0).symm, h0.symm]

/-- The ordinary prime sieve has one forbidden class, with a gain of two
further classes at each prime in the designated progressions. -/
theorem brun_bad_residues_card {r : ℕ} (hr : r.Prime) :
    (brunBadResidues r).card = 1 + (if r%105∈squareSieveResidues105 then 2 else 0) := by
  by_cases h : r%105∈squareSieveResidues105
  · simpa [brunBadResidues, hr, h] using
      brun_cubic_roots_card hr ((squareSieveResidues105_iff r).mp h).1
  · simp [brunBadResidues, h]

/-- Every eligible prime above the sieve cutoff survives every local test. -/
theorem brun_avoids_bad_residues {x z r : ℕ} (hx : squareSieveAdmissible x)
    (hz : z < x) (hr : r.Prime) (hle : r ≤ z) : (x : ZMod r) ∉ brunBadResidues r := by
  obtain ⟨xp,avoid⟩ := (squareSieveAdmissible_iff_zmod x).mp hx
  by_cases h : r%105∈squareSieveResidues105
  · simpa [brunBadResidues, hr, h] using avoid r hr h
  · simpa [brunBadResidues, h, ZMod.natCast_eq_zero_iff] using
      (show ¬ r ∣ x by
        intro d
        have eq := (Nat.prime_dvd_prime_iff_eq hr xp).mp d
        omega)

/-- Specialization to every actual ordinary square base of a structured
perfect-number candidate. -/
theorem FiveThirdsSupplierChain.ordinary_avoids_brun_residues {N p x z r : ℕ}
    (c : FiveThirdsSupplierChain N p) (hx : x∈forkOrdinary N p)
    (hz : z<x) (hr : r.Prime) (hle : r≤z) : (x : ZMod r) ∉ brunBadResidues r :=
  brun_avoids_bad_residues (c.ordinary_square_sieve_admissible hx) hz hr hle

end OddPerfect.FiveThirds
