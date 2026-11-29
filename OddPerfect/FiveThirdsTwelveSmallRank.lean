module

public import OddPerfect.FiveThirdsQuadraticCharacters
public import OddPerfect.FiveThirdsTwelveCappedChecks
import all OddPerfect.FiveThirdsTwelveCappedChecks
public import OddPerfect.FiveThirdsResidualFloorCheck
import all OddPerfect.FiveThirdsResidualFloorCheck
import all OddPerfect.FiveThirdsTwelveDisjointOutputs
import Mathlib.Tactic.NormNum.Prime
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient

/-!
# Checking quadratic characters of stripped geometric sums

BRANCH_MAP: A1. Each residual is checked modulo the product of 35 odd
primes. A single modular exponentiation recovers its residue for every
character column. At index 12911 the sources 83 and 107 actually share a
prime, so a proof of pairwise coprimality cannot exclude this selection.
-/
public section
set_option Elab.async false
namespace OddPerfect.FiveThirds.TwelveSmallRank
open Finset

/-- The complete character alphabet used in the finite numerical replay. -/
@[expose] def columns : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,
  79,83,89,97,101,103,107,109,113,127,131,137,139,149,151]
@[expose] def modulus := columns.prod
@[expose] def residual (p n s : ℕ) := (p^n-1)/((p-1)*s)
@[expose] def columnCheck (a q : ℕ) (negative : Bool) : Bool :=
  a % q != 0 && ((TwelveCapped.nibblePower 2 (a%q) (q/2) q != 1) == negative)

private theorem column_sound {a q : ℕ} {bit : Bool} (prime : q.Prime)
    (check : columnCheck a q bit = true) : jacobiSym (a:ℤ) q = if bit then -1 else 1 := by
  let _ : Fact q.Prime := ⟨prime⟩
  have check' := check
  simp only [columnCheck, Bool.and_eq_true] at check'
  have nonzero : a % q ≠ 0 := by simpa using check'.1
  have zne : (a:ZMod q) ≠ 0 := fun h => nonzero (Nat.mod_eq_zero_of_dvd
    ((ZMod.natCast_eq_zero_iff a q).mp h))
  have power : (a:ZMod q)^(q/2)=1 ↔ TwelveCapped.nibblePower 2 (a%q) (q/2) q = 1 := by
    rw [TwelveCapped.nibblePower_eq,←Nat.pow_mod,←Nat.cast_pow]
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff (a^(q/2)) 1 q).trans (by
      change ((a^(q/2))%q=1%q) ↔ _
      rw [Nat.mod_eq_of_lt prime.one_lt])
  rw [←jacobiSym.legendreSym.to_jacobiSym]
  cases bit with
  | false =>
    apply (legendreSym.eq_one_iff' q zne).mpr
    apply (ZMod.euler_criterion q zne).mpr
    apply power.mpr
    simpa [columnCheck,nonzero] using check
  | true =>
    apply (legendreSym.eq_neg_one_iff' q).mpr
    intro sq
    have yes := power.mp ((ZMod.euler_criterion q zne).mp sq)
    simp [columnCheck,yes] at check

/-- All 35 signs are verified from one modular residue, with an explicit
nonzero test at each column; bits are indexed from the least significant. -/
@[expose] def rowCheck (p n s cache bits : ℕ) : Bool :=
  (TwelveCapped.residueAt p n ((p-1)*s) modulus == cache) &&
    columns.zipIdx.all (fun qi => columnCheck cache qi.1 (bits.testBit qi.2))

theorem row_sign {p n s cache bits q i : ℕ} (hp : 1<p) (hs : 0<s)
    (checked : rowCheck p n s cache bits = true) (position : (q,i) ∈ columns.zipIdx) :
    jacobiSym (residual p n s : ℤ) q = if bits.testBit i then -1 else 1 := by
  have qmem : q ∈ columns := by
    have mapped := List.mem_map_of_mem (f := Prod.fst) position
    simpa using mapped
  have qp : q.Prime := of_decide_eq_true (List.all_eq_true.mp
    (by decide +kernel : columns.all (fun x => decide x.Prime) = true) q qmem)
  simp only [rowCheck,Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨equal,table⟩ := checked
  have eq := equal
  rw [TwelveCapped.residueAt_eq (by omega : 0<p) (Nat.mul_pos (by omega) hs)
    (by decide +kernel : 0<modulus)] at eq
  have modq : residual p n s % q = cache % q := by
    rw [←eq]
    exact (Nat.mod_mod_of_dvd _ (List.dvd_prod qmem)).symm
  exact (jacobiSym.mod_left' (by exact_mod_cast modq)).trans
    (column_sound qp (List.all_eq_true.mp table (q,i) position))


/-- Besides possible factors of `2*(p-1)`, exact order n puts every
small residual prime in this short arithmetic progression. -/
@[expose] def floorProduct (p n bound depth : ℕ) :=
  2*(p-1) * ResidualFloor.initialTerms (2*n) (2*n+1) depth ((bound-1)/(2*n))

@[expose] def floorCheck (p n s bound depth : ℕ) : Bool :=
  let F := floorProduct p n bound depth
  decide ((bound-1)/(2*n) ≤ 2^depth ∧ 0 < F ∧
    (TwelveCapped.residueAt p n ((p-1)*s) F).Coprime F)

theorem row_floor {p n s bound depth q : ℕ} (hp : 1<p) (hs : 0<s)
    (primeLength : n.Prime) (oddLength : Odd n) (div : residual p n s ∣ p^n-1)
    (checked : floorCheck p n s bound depth = true) (prime : q.Prime)
    (factor : q ∣ residual p n s) : bound < q := by
  let F := floorProduct p n bound depth
  have cert := of_decide_eq_true checked
  change ((bound-1)/(2*n) ≤ 2^depth ∧ 0<F ∧
    (TwelveCapped.residueAt p n ((p-1)*s) F).Coprime F) at cert
  obtain ⟨width,fpos,cop⟩ := cert
  rw [TwelveCapped.residueAt_eq (by omega : 0<p) (Nat.mul_pos (by omega) hs) fpos] at cop
  change ((residual p n s)%F).Coprime F at cop
  have actual : (residual p n s).Coprime F := by
    change (residual p n s).gcd F = 1
    rw [Nat.gcd_comm,Nat.gcd_rec]
    exact cop
  have avoids := prime.coprime_iff_not_dvd.mp (actual.coprime_dvd_left factor)
  have htwo : 2 ∣ F := dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
  have hbase : p-1 ∣ F := dvd_mul_of_dvd_left (dvd_mul_left (p-1) 2) _
  let _ : Fact q.Prime := ⟨prime⟩
  have con := (Nat.modEq_iff_dvd' (Nat.one_le_pow n p hp.le)).mpr (factor.trans div)
  have power : (p:ZMod q)^n = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (p^n) 1 q).mpr con.symm
  have nonzero : (p:ZMod q) ≠ 0 := by
    intro z
    simp [z,primeLength.ne_zero] at power
  have notOne : orderOf (p:ZMod q) ≠ 1 := by
    intro one
    have hx := orderOf_eq_one_iff.mp one
    have pm : p ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff p 1 q).mp (by simpa using hx)
    exact avoids (((Nat.modEq_iff_dvd' hp.le).mp pm.symm).trans hbase)
  have order := ((Nat.dvd_prime primeLength).mp (orderOf_dvd_of_pow_eq_one power)).resolve_left notOne
  have divides := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [order] at divides
  have qodd := prime.odd_of_ne_two (fun eq => avoids (eq ▸ htwo))
  obtain ⟨j,hj⟩ := qodd
  obtain ⟨k,hk⟩ := (Nat.prime_two.coprime_iff_not_dvd.mpr oddLength.not_two_dvd_nat
    ).mul_dvd_of_dvd_of_dvd (show 2 ∣ q-1 by omega) divides
  by_contra! small
  have qpos := prime.one_lt
  have kpos : 0 < k := by
    by_contra! z
    have eq : k=0 := by omega
    rw [eq,Nat.mul_zero] at hk
    omega
  have count : k ≤ (bound-1)/(2*n) :=
    (Nat.le_div_iff_mul_le (by have := primeLength.pos; omega)).mpr (by
      rw [Nat.mul_comm k]
      omega)
  have eq : 2*n+1+(2*n)*(k-1)=q := by
    have add : k=1+(k-1) := by omega
    have parts := congrArg (fun t => 2*n*t) add
    simp only [Nat.mul_add,Nat.mul_one] at parts
    omega
  apply avoids
  apply dvd_mul_of_dvd_right _ _
  rw [←eq]
  exact ResidualFloor.initialTerms_dvd (show k-1<(bound-1)/(2*n) by omega) width

/-- The small-prime test and exact stripping place all residual primes
in the large cofactor support, with no bound on the size of that support. -/
theorem cofactor_row_support {v p n s bound depth : ℕ} (hv : 0<v)
    (balance : 61*ArithmeticFunction.sigma 1 v = 65*v) (member : p ∈ v.primeFactors)
    (primeLength : n.Prime) (oddLength : Odd n) (length : n ∣ v.factorization p+1)
    (hs : 0<s) (strip : s ∣ TwelveCapped.quotient p n) (threshold : 65≤bound)
    (checked : floorCheck p n s bound depth = true) :
    (residual p n s).primeFactors ⊆ v.primeFactors.filter (fun q => bound<q) := by
  intro q qm
  have hp := (Nat.prime_of_mem_primeFactors member).one_lt
  have sub : residual p n s ∣ TwelveCapped.quotient p n := by
    exact (Nat.div_div_eq_div_mul _ _ _ ▸ Nat.div_dvd_of_dvd strip :
      (p^n-1)/((p-1)*s) ∣ TwelveCapped.quotient p n)
  rw [TwelveCapped.quotient_eq_geom hp] at sub
  have div : residual p n s ∣ p^n-1 := by
    apply sub.trans
    rw [TwelveDisjoint.geom,←geom_sum_mul_of_one_le hp.le]
    exact dvd_mul_right _ _
  have qp := Nat.prime_of_mem_primeFactors qm
  have qr := Nat.dvd_of_mem_primeFactors qm
  have large := row_floor hp hs primeLength oddLength div checked qp qr
  have qv := (qp.dvd_mul.mp (qr.trans (sub.trans
    (TwelveDisjoint.geom_divides hv balance member primeLength length)))).resolve_left
    (fun q65 => (Nat.le_of_dvd (by decide : 0<65) q65).not_gt (by omega))
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qv,hv.ne'⟩,large⟩

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000

@[expose] def sampleBases : Finset ℕ := {61,83,107}
@[expose] def sampleCache (p : ℕ) :=
  if p=61 then 44149418836043250091868853530333276875679600662197566475566
  else if p=83 then 55468009587385709178931323670963704657782994826017907815508
  else 40590110340261334147119645078690987091653937814549713750792
@[expose] def sampleCode (p : ℕ) :=
  if p=61 then 2621455585 else if p=83 then 19219076690 else 33034262438
@[expose] def sampleBit (p q : ℕ) := (sampleCode p).testBit (columns.idxOf q)

private theorem rows_checked : ∀ p ∈ sampleBases,
    rowCheck p 12911 1 (sampleCache p) (sampleCode p) = true := by decide +kernel

private theorem floors_checked : ∀ p ∈ sampleBases,
    floorCheck p 12911 1 100000 2 = true := by decide +kernel

/-- The failure of pairwise coprimality at the sample index is witnessed
by an eligible prime exceeding the certified floor. -/
theorem shared_prime_at_index_12911 : Nat.Prime 103289 ∧
    103289 ∣ residual 83 12911 1 ∧ 103289 ∣ residual 107 12911 1 := by
  have zero {p : ℕ} (hp : 1<p)
      (check : TwelveCapped.residueAt p 12911 ((p-1)*1) 103289 = 0) :
      103289 ∣ residual p 12911 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [TwelveCapped.residueAt_eq (by omega : 0<p) (by omega) (by decide)] at check
    exact check
  exact ⟨by norm_num1,zero (by decide) (by decide +kernel),zero (by decide) (by decide +kernel)⟩

/-- Regardless of their shared prime 103289, the three component sums
at this common index require three distinct cofactor primes above 100000. -/
theorem three_large_at_index_12911 {v : ℕ} (hv : 0<v)
    (balance : 61*ArithmeticFunction.sigma 1 v = 65*v)
    (members : sampleBases ⊆ v.primeFactors)
    (lengths : ∀ p ∈ sampleBases, 12911 ∣ v.factorization p+1) :
    3 ≤ (v.primeFactors.filter (fun q => 100000<q)).card := by
  let P := v.primeFactors.filter (fun q => 100000<q)
  have idx : Nat.Prime 12911 := by norm_num1
  have support : ∀ p ∈ sampleBases, (residual p 12911 1).primeFactors ⊆ P :=
    fun p pm => cofactor_row_support hv balance (members pm) idx (by decide) (lengths p pm)
      (by decide) (one_dvd _) (by decide) (floors_checked p pm)
  let Q : Finset ℕ := {3,5,7}
  have positions : ∀ q ∈ Q, (q,columns.idxOf q) ∈ columns.zipIdx := by decide +kernel
  have h := CharacterRank.card_le_of_jacobi_bit_certificate sampleBases
    (fun p => residual p 12911 1) P support Q sampleBit (by
      intro p pm q qm
      exact row_sign (Nat.prime_of_mem_primeFactors (members pm)).one_lt (by decide)
        (rows_checked p pm) (positions q qm)) (by decide +kernel)
  exact h

end OddPerfect.FiveThirds.TwelveSmallRank
