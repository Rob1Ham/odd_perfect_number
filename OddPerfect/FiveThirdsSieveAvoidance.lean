module

public import OddPerfect.FiveThirdsFixedRank
import all OddPerfect.FiveThirdsFixedRank

/-!
# Uniform quadratic congruence avoidance for ordinary square components

BRANCH_MAP: ROOT. Narrow the exact-five two-high branch to candidates whose
ordinary square bases avoid every forbidden quadratic residue class, uniformly
in the exponent at three and in the high supplier.

A forbidden divisor of r²+r+1 prevents a prime r from occurring as an ordinary
square. If r cannot be the high supplier either, then both r and all its
occurrences in ordinary square divisor sums are excluded.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

/-- Six reduced classes modulo 105 which exclude the supplier role and force
the forbidden prime 7 from an ordinary square component. -/
@[expose] def squareSieveResidues105 : Finset ℕ := {4,37,58,67,79,88}

/-- A branch-independent predicate on possible ordinary square bases. -/
def squareSieveAdmissible (x : ℕ) : Prop :=
  x.Prime ∧ ∀ r : ℕ, r.Prime → r%105∈squareSieveResidues105 → ¬r∣x*(x^2+x+1)

/-- Exact table for the six reduced classes, including the two nontrivial
cube roots modulo seven. -/
theorem squareSieveResidues105_iff (r : ℕ) : r%105∈squareSieveResidues105 ↔
    r%3=1 ∧ (r%7=2 ∨ r%7=4) ∧ r%5≠0 ∧ r%5≠1 := by
  have table : ∀ a∈List.range 105, a∈squareSieveResidues105 ↔
      a%3=1 ∧ (a%7=2 ∨ a%7=4) ∧ a%5≠0 ∧ a%5≠1 := by decide +kernel
  have mod (d : ℕ) (hd : d∣105) : (r%105)%d=r%d := (Nat.mod_modEq r 105).of_dvd hd
  simpa only [mod 3 (by decide),mod 7 (by decide),mod 5 (by decide)] using
    table (r%105) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))

theorem seven_dvd_square_sum_iff (r : ℕ) : 7∣r^2+r+1 ↔ r%7=2 ∨ r%7=4 := by
  have table : ∀ a∈List.range 7, 7∣a^2+a+1 ↔ a=2 ∨ a=4 := by decide
  have m := (Nat.mod_modEq r 7).symm
  have g := ((m.pow 2).add m).add (Nat.ModEq.refl 1)
  exact (g.dvd_iff dvd_rfl).trans (table (r%7) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))

/-- A prime with a forbidden output in its quadratic divisor sum can divide
the candidate only as the unique high supplier, irrespective of its residue
modulo 5. -/
theorem FiveThirdsSupplierChain.forbidden_square_root_eq_supplier {N p r q : ℕ}
    (c : FiveThirdsSupplierChain N p) (hr : r.Prime) (hlo : 5<r) (hq : q.Prime) (qlo : 7≤q)
    (nq : ¬q∣N) (output : q∣r^2+r+1) (rd : r∣N) : r=p := by
  by_contra ne
  exact nq (c.step r rd hr (by omega) (by omega) ne q hq qlo output)

/-- All ordinary square sources obey the same forbidden-prime rule; the
only possible exception for every source together is the single supplier p. -/
theorem FiveThirdsSupplierChain.forbidden_square_root_avoidance {N p r q : ℕ}
    (c : FiveThirdsSupplierChain N p) (hr : r.Prime) (hlo : 5<r) (hq : q.Prime) (qlo : 7≤q)
    (nq : ¬q∣N) (output : q∣r^2+r+1) (ne : r≠p) :
    ¬r∣N ∧ ∀ x∈forkOrdinary N p, ¬r∣x*(x^2+x+1) := by
  have nr : ¬r∣N := fun rd => ne (c.forbidden_square_root_eq_supplier hr hlo hq qlo nq output rd)
  refine ⟨nr,?_⟩
  intro x hx div
  obtain ⟨xp,xd,x3,x5,xp',_,_⟩ := ordinary_facts c hx
  rcases hr.dvd_mul.mp div with base|sum
  · exact nr (base.trans xd)
  · have odd := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
    exact nr (c.step x xd xp x3 x5 xp' r hr (by omega) sum)

/-- In particular 7, 13 and 19 each generate forbidden classes, with just p
as a possible high-role exception. -/
theorem FiveThirdsSupplierChain.sieve_three_targets {N p r q : ℕ} (c : FiveThirdsSupplierChain N p)
    (hr : r.Prime) (hlo : 5<r) (target : q∈({7,13,19}:Finset ℕ)) (output : q∣r^2+r+1) :
    r=p ∨ (¬r∣N ∧ ∀ x∈forkOrdinary N p, ¬r∣x*(x^2+x+1)) := by
  by_cases h : r=p
  · exact Or.inl h
  right
  have facts : q.Prime ∧ 7≤q ∧ q≤1000 := by
    simp only [mem_insert,mem_singleton] at target
    rcases target with rfl|rfl|rfl <;> decide
  exact c.forbidden_square_root_avoidance hr hlo facts.1 facts.2.1
    (c.fork_no_prime_le_1000 facts.1 facts.2.1 facts.2.2) output h

/-- Every prime in the six specified progressions is absent from the
candidate and from every ordinary square divisor sum. -/
theorem FiveThirdsSupplierChain.sieve_avoidance_105 {N p r : ℕ} (c : FiveThirdsSupplierChain N p)
    (hr : r.Prime) (hs : r%105∈squareSieveResidues105) :
    ¬r∣N ∧ ∀ x∈forkOrdinary N p, ¬r∣x*(x^2+x+1) := by
  obtain ⟨_,roots,_,res5⟩ := (squareSieveResidues105_iff r).mp hs
  have large : 5<r := by
    by_contra! small
    exact (by decide : ∀ a∈List.range 6,a.Prime → a%105∉squareSieveResidues105)
      r (List.mem_range.mpr (by omega)) hr hs
  have ne : r≠p := by have := c.p15; omega
  exact c.forbidden_square_root_avoidance hr large (by decide : Nat.Prime 7) le_rfl c.no7
    ((seven_dvd_square_sum_iff r).mpr roots) ne

/-- Equivalent residue-field sieve condition, with the excluded residues
given by a fixed polynomial rather than by integer divisibility. -/
theorem squareSieveAdmissible_iff_zmod (x : ℕ) : squareSieveAdmissible x ↔
    x.Prime ∧ ∀ r : ℕ, r.Prime → r%105∈squareSieveResidues105 →
      (x:ZMod r)*((x:ZMod r)^2+x+1)≠0 := by
  have iffZero (r : ℕ) : r∣x*(x^2+x+1) ↔ (x:ZMod r)*((x:ZMod r)^2+x+1)=0 := by
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  constructor
  · rintro ⟨xp,avoid⟩
    exact ⟨xp,fun r hr hm hz => avoid r hr hm ((iffZero r).mpr hz)⟩
  · rintro ⟨xp,avoid⟩
    exact ⟨xp,fun r hr hm hd => avoid r hr hm ((iffZero r).mp hd)⟩

/-- A universal inclusion for counting eligible primes independently of
the exponent at 3 and the high supplier. -/
theorem FiveThirdsSupplierChain.ordinary_square_sieve_admissible {N p x : ℕ}
    (c : FiveThirdsSupplierChain N p) (hx : x∈forkOrdinary N p) : squareSieveAdmissible x :=
  ⟨(ordinary_facts c hx).1, fun _ hr hs => (c.sieve_avoidance_105 hr hs).2 x hx⟩

end OddPerfect.FiveThirds
