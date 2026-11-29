module

public import OddPerfect.GeometricSquareClass
public import OddPerfect.FiveThirdsLength101
import all OddPerfect.FiveThirdsSixtyOneFourthLengthThree
import OddPerfect.SizeIndex160.Primes17
import OddPerfect.FiveThirdsForkClosure

/-!
# Periodic exclusions and forced suppliers for base-three repunit primes

BRANCH_MAP: ROOT. Exclude every 101-or-larger repunit-prime length in seven
residue classes modulo 60 when it divides the exponent length at three, and
force the unique high supplier in three further classes. The periodic argument
applies to positive lengths of any size. In particular it decides E=102.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

/-- At these residues both possible roles of a repunit prime are excluded. -/
@[expose] def excludedRepunitResidues : Finset ℕ := {11,17,23,29,43,47,59}

/-- At these residues a repunit prime cannot occur as an ordinary square. -/
@[expose] def supplierRepunitResidues : Finset ℕ := {13,41,53}

namespace PeriodicRepunit

private abbrev modulus := 15*7*11*61
private def quad (x : ℕ) := x^2+x+1
private def fifth (x : ℕ) := x^4+x^3+x^2+x+1

private theorem mono : StrictMono (geometricBlock 3) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp [geometricBlock,sum_range_succ]

private theorem period (r k : ℕ) (hr : 0<r) :
    geometricBlock 3 (r+60*k) ≡ geometricBlock 3 r [MOD modulus] := by
  have split : geometricBlock 3 (r+60*k)=geometricBlock 3 r+3^r*geometricBlock 3 (60*k) := by
    simp only [geometricBlock,sum_range_add,pow_add,mul_sum]
  rw [split,geometricBlock_mul,←Nat.mul_assoc]
  apply Nat.add_modEq_left_iff.mpr
  have hcycle : modulus∣3*geometricBlock 3 60 := by decide +kernel
  apply dvd_mul_of_dvd_left _ _
  exact hcycle.trans (Nat.mul_dvd_mul_right (dvd_pow_self _ hr.ne') _)

private theorem reduce {l : ℕ} (hpos : 0<l%60) :
    geometricBlock 3 l ≡ geometricBlock 3 (l%60) [MOD modulus] := by
  simpa only [Nat.mod_add_div] using period (l%60) (l/60) hpos

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rows : ∀ r∈List.range 60,
    let x := geometricBlock 3 r
    (r∈excludedRepunitResidues →
      (7∣quad x ∨ 61∣quad x) ∧ (x%15≠1 ∨ 11∣fifth x ∨ 61∣fifth x)) ∧
    (r∈supplierRepunitResidues → (7∣quad x ∨ 61∣quad x)) := by decide +kernel

private theorem transfer_quad {a b m : ℕ} (h : a≡b [MOD modulus]) (hd : m∣modulus)
    (dvd : m∣quad b) : m∣quad a := by
  have x := h.of_dvd hd
  exact ((((x.pow 2).add x).add (Nat.ModEq.refl 1)).dvd_iff (dvd_refl m)).mpr dvd

private theorem transfer_fifth {a b m : ℕ} (h : a≡b [MOD modulus]) (hd : m∣modulus)
    (dvd : m∣fifth b) : m∣fifth a := by
  have x := h.of_dvd hd
  exact ((((((x.pow 4).add (x.pow 3)).add (x.pow 2)).add x).add
    (Nat.ModEq.refl 1)).dvd_iff (dvd_refl m)).mpr dvd

private theorem lower {l : ℕ} (hl : 3≤l%60) : 5<geometricBlock 3 l :=
  (by decide : 5<geometricBlock 3 3).trans_le (mono.monotone (hl.trans (Nat.mod_le _ _)))

private theorem divides {N p l : ℕ} (c : FiveThirdsSupplierChain N p) (lo : 3≤l%60)
    (hp : (geometricBlock 3 l).Prime) (hl : l∣N.factorization 3+1) : geometricBlock 3 l∣N := by
  have big := lower lo
  have pos := lo.trans (Nat.mod_le l 60)
  have eq : l-1+1=l := by omega
  have divis : geometricBlock 3 l∣∑ i∈range (l-1+1), (3:ℕ)^i := by rw [eq]; exact dvd_refl _
  apply Nat.dvd_of_mem_primeFactors
  exact length_target (k:=l-1) c.perfect Nat.prime_three hp (hp.odd_of_ne_two (by omega)) divis
    (by simpa only [eq] using hl)

private theorem forced {N p l : ℕ} (c : FiveThirdsSupplierChain N p) (lo : 3≤l%60)
    (hp : (geometricBlock 3 l).Prime) (hl : l∣N.factorization 3+1)
    (hbad : 7∣quad (geometricBlock 3 (l%60)) ∨ 61∣quad (geometricBlock 3 (l%60))) :
    geometricBlock 3 l=p := by
  by_contra ne
  have big := lower lo
  have act := c.step _ (divides c lo hp hl) hp (by omega) (by omega) ne
  have hmod := reduce (show 0<l%60 by omega)
  rcases hbad with h|h
  · exact c.no7 (act 7 (by decide) (by decide) (transfer_quad hmod (by decide) h))
  · exact c.no_thirteen_sixty_one.2 (act 61 (by decide) (by decide) (transfer_quad hmod (by decide) h))

end PeriodicRepunit

open PeriodicRepunit

/-- A prime base-three repunit at one of the seven excluded length residues
cannot be a component forced by the length at 3. -/
theorem FiveThirdsSupplierChain.no_periodic_repunit_length {N p l : ℕ}
    (c : FiveThirdsSupplierChain N p) (hp : (geometricBlock 3 l).Prime)
    (hres : l%60∈excludedRepunitResidues) : ¬l∣N.factorization 3+1 := by
  intro hl
  have low : 3≤l%60 := by
    simp only [excludedRepunitResidues,mem_insert,mem_singleton] at hres
    omega
  obtain ⟨sq,fifthRole⟩ := (rows (l%60) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))).1 hres
  have eq := forced c low hp hl sq
  have hmod := reduce (show 0<l%60 by omega)
  rw [eq] at hmod
  rcases fifthRole with bad|h|h
  · have res : p%15=geometricBlock 3 (l%60)%15 := hmod.of_dvd (by decide : 15∣modulus)
    exact bad (res.symm.trans c.p15)
  · exact c.no11 (c.start 11 (by decide) (by decide) (transfer_fifth hmod (by decide) h))
  · exact c.no_thirteen_sixty_one.2 (c.start 61 (by decide) (by decide) (transfer_fifth hmod (by decide) h))

/-- The other three residue classes force the repunit prime to equal the
unique high supplier away from 3. -/
theorem FiveThirdsSupplierChain.periodic_repunit_eq_supplier {N p l : ℕ}
    (c : FiveThirdsSupplierChain N p) (hp : (geometricBlock 3 l).Prime)
    (hres : l%60∈supplierRepunitResidues) (hl : l∣N.factorization 3+1) :
    geometricBlock 3 l=p := by
  have lo : 3≤l%60 := by
    simp only [supplierRepunitResidues,mem_insert,mem_singleton] at hres
    omega
  exact forced c lo hp hl ((rows (l%60) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))).2 hres)

/-- Two high-role repunit primes forced by the same length at 3 have
the same length. -/
theorem FiveThirdsSupplierChain.periodic_repunit_length_unique {N p l k : ℕ}
    (c : FiveThirdsSupplierChain N p)
    (lp : (geometricBlock 3 l).Prime) (lr : l%60∈supplierRepunitResidues) (ld : l∣N.factorization 3+1)
    (kp : (geometricBlock 3 k).Prime) (kr : k%60∈supplierRepunitResidues) (kd : k∣N.factorization 3+1) :
    l=k := mono.injective ((c.periodic_repunit_eq_supplier lp lr ld).trans
      (c.periodic_repunit_eq_supplier kp kr kd).symm)

/-- On the exact-five branch with at most two fourth powers, the seven
residues exclude every multiple of each prime-repunit length in the table. -/
theorem five_thirds_no_periodic_repunit_length {N l : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2)
    (hp : (geometricBlock 3 l).Prime) (hres : l%60∈excludedRepunitResidues) :
    ¬l∣N.factorization 3+1 := by
  obtain ⟨_,c⟩ := exists_five_thirds_supplier_chain ho hN h5 cap
  exact c.no_periodic_repunit_length hp hres

/-- The length 103 is excluded at every multiple. -/
theorem five_thirds_no_three_length_103 {N : ℕ} (ho : Odd N) (hN : N.Perfect) (h5 : N.factorization 5=1)
    (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) : ¬103∣N.factorization 3+1 := by
  have hp : (6957596529882152968992225251835887181478451547013 : ℕ).Prime :=
    IndexComponent.Size160.bankLeaf168.prime_of_contains IndexComponent.Size160.bankLeaf168_valid
      (by decide +kernel)
  exact five_thirds_no_periodic_repunit_length ho hN h5 cap ((by decide +kernel :
    geometricBlock 3 103=6957596529882152968992225251835887181478451547013) ▸ hp) (by decide)

/-- The decision for the exact exponent E=102 is false. -/
theorem fixedThreeExists_102_eq_false : fixedThreeExists 102=false := by
  apply Bool.eq_false_iff.mpr
  intro test
  obtain ⟨N,ho,hN,h5,h3,cap⟩ := (fixedThreeExists_iff 102).mp test
  exact five_thirds_no_three_length_103 ho hN h5 cap (by simp [h3])

/-- The exponent at 3 is at least 106 in the exact-five, two-fourth-power
family. The prime factors 101 and 103 have both been excluded from its length. -/
theorem five_thirds_three_exponent_ge_106 {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) :
    106≤N.factorization 3 := by
  obtain ⟨p,c⟩ := exists_five_thirds_supplier_chain ho hN h5 cap
  let L := N.factorization 3+1
  have hL : 1<L := by dsimp [L]; have := c.three; omega
  have pr := Nat.minFac_prime (by omega : L≠1)
  have div := Nat.minFac_dvd L
  have lo := (five_thirds_two_high_fork_restrictions ho hN h5 cap).2.2 L.minFac pr div
  have size := Nat.le_of_dvd (by omega : 0<L) div
  by_contra! small
  have lhi : L<107 := by dsimp only [L]; omega
  have hi := size.trans_lt lhi
  have cases : ∀ n∈List.range 107, 101≤n → n.Prime → n=101 ∨ n=103 := by decide +kernel
  rcases cases L.minFac (List.mem_range.mpr hi) lo pr with h|h <;> rw [h] at div
  · exact five_thirds_no_three_length_101 ho hN h5 cap div
  · exact five_thirds_no_three_length_103 ho hN h5 cap div

end OddPerfect.FiveThirds
