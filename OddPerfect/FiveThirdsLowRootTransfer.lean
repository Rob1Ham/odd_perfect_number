module

public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.Ring

/-!
# Small bases cannot transfer the low root

BRANCH_MAP: A1. A logarithm of the geometric sum fixes the logarithm of the
base modulo 61^12. Checking its sixty possible torsion classes already
excludes every base through 10^17 at modulus 61^13.
-/

public section
namespace OddPerfect.FiveThirds.LowRootTransfer
open Mathlib.Tactic.Primality

private abbrev T := 61^12
private abbrev M := 61^13
private abbrev period := 60*T
private abbrev target : ℕ := (M-1)/60
/-- Checked discrete logarithm of the target to base two. -/
private abbrev E := 2818875693161075548980
/-- Checked residue of 2 raised to 61^12, generating the sixty alternatives. -/
private abbrev torsion : ℕ := 4237492103210612085906
private abbrev limit := 10^17

private theorem pow_cast (a n : ℕ) :
    (a : ZMod M)^n = (powMod a n M : ℕ) := by
  rw [powMod_def, ZMod.natCast_mod, Nat.cast_pow]

private noncomputable def gen : (ZMod M)ˣ := ZMod.unitOfCoprime 2 (by decide +kernel)

private theorem val_gen : (gen : ZMod M) = 2 := ZMod.coe_unitOfCoprime _ _

private theorem gen_order : orderOf gen = period := by
  have test {n} (num : powMod 2 n M ≠ 1) : gen^n ≠ 1 := by
    intro eq
    have val := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) eq
    change (gen : ZMod M)^n = 1 at val
    rw [val_gen] at val
    change ((2 : ℕ) : ZMod M)^n = 1 at val
    have v := congrArg ZMod.val val
    rw [← Nat.cast_pow, ZMod.val_natCast, ← powMod_def,
      ZMod.val_one'' (by decide)] at v
    exact num v
  apply orderOf_eq_of_pow_and_pow_div_prime
  · apply Units.ext
    change (gen : ZMod M)^period = 1
    rw [val_gen]
    simpa using (pow_cast 2 period).trans (congrArg (fun z : ℕ => (z : ZMod M))
      (by decide +kernel : powMod 2 period M = 1))
  · intro p hp hd
    have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=61 := by
      rcases hp.dvd_mul.mp hd with small|power
      · have mem := Nat.mem_primeFactors.mpr ⟨hp,small,(by decide : (60:ℕ)≠0)⟩
        rw [show (60:ℕ).primeFactors = {2,3,5} by decide +kernel] at mem
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        tauto
      · have div := hp.dvd_of_dvd_pow power
        exact Or.inr (Or.inr (Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 61)).mp div).resolve_left hp.ne_one)))
    rcases cases with rfl | rfl | rfl | rfl <;> exact test (by decide +kernel)

private theorem unit_exponent (u : (ZMod M)ˣ) : ∃ x < period, gen^x=u := by
  let f : Fin period → (ZMod M)ˣ := fun i => gen^(i:ℕ)
  have inj : Function.Injective f := by
    intro i j eq
    have li : i.val < orderOf gen := gen_order.symm ▸ i.isLt
    have lj : j.val < orderOf gen := gen_order.symm ▸ j.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf (x := gen) li lj eq)
  have cards : Fintype.card (Fin period) = Fintype.card (ZMod M)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ (by decide : Nat.Prime 61) 12]
    decide +kernel
  obtain ⟨i,hi⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,cards⟩).2 u
  exact ⟨i,i.isLt,hi⟩

/-- Euler inversion proposes the logarithm. The table checks its defining
linear congruence for every eligible exponent. -/
private def candidateExp (b : ℕ) : ℕ := E * powMod b (60*61^11-1) T % T

private def walk : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, x => decide (limit < x) && walk n (x*torsion%M)

private theorem walk_sound {r j n : ℕ} (ok : walk n (2^r%M) = true) (hj : j < n) :
    limit < 2^(r+T*j)%M := by
  induction n generalizing r j with
  | zero => omega
  | succ n ih =>
    rw [walk, Bool.and_eq_true] at ok
    cases j with
    | zero => simpa using of_decide_eq_true ok.1
    | succ k =>
      have step := ok.2
      have zeta : 2^T%M = torsion := (powMod_def 2 T M).symm.trans (by decide +kernel)
      rw [← zeta, Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_add] at step
      have next := ih step (by omega : k<n)
      simpa only [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using next

private def good (b : ℕ) : Bool :=
  if b=0 ∨ 61 ∣ b then true else
    decide (T.Coprime (5*b) ∧ (5*b*candidateExp b)%T = (5*E)%T) &&
      walk 60 (powMod 2 (candidateExp b) M)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 40000000 in
private theorem checked : (List.range 138).all (fun i =>
    (List.range 16).all (fun j => good (16*i+j))) = true := by decide +kernel

private theorem row {b : ℕ} (pos : 0 < b) (cap : b ≤ 2193) (cop : ¬61 ∣ b) :
    T.Coprime (5*b) ∧ 5*b*candidateExp b ≡ 5*E [MOD T] ∧ walk 60 (2^(candidateExp b)%M)=true := by
  have block := List.all_eq_true.mp checked (b/16) (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp block (b%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change good (16*(b/16)+b%16) = true at cell
  rw [Nat.div_add_mod, good, ite_eq_right (not_or.mpr ⟨pos.ne',cop⟩), Bool.and_eq_true] at cell
  have both := of_decide_eq_true cell.1
  exact ⟨both.1,both.2,by simpa only [powMod_def] using cell.2⟩

private theorem exclude {q b : ℕ} (pos : 0 < b) (cap : b ≤ 2193)
    (small : q ≤ limit) (power : q^(5*b) ≡ target^5 [MOD M]) : False := by
  have prime : Nat.Prime 61 := by decide
  have qcop : ¬61 ∣ q := by
    intro dv
    have eq := (Nat.modEq_zero_iff_dvd.mpr dv).pow (5*b)
    rw [zero_pow (by omega : 5*b ≠ 0)] at eq
    have reduced := Nat.ModEq.of_dvd (by decide +kernel : 61 ∣ M) power
    exact (by decide +kernel : ¬ 0 ≡ target^5 [MOD 61]) (eq.symm.trans reduced)
  let u := ZMod.unitOfCoprime q ((prime.coprime_iff_not_dvd.mpr qcop).symm.pow_right 13)
  obtain ⟨x,xlt,hx⟩ := unit_exponent u
  have px : (2 : ZMod M)^x = (q : ZMod M) := by
    have val := congrArg (fun a : (ZMod M)ˣ => (a : ZMod M)) hx
    change (gen : ZMod M)^x = (u : ZMod M) at val
    simpa only [val_gen,u,ZMod.coe_unitOfCoprime] using val
  have targetEq : (2 : ZMod M)^E = target := by
    simpa using (pow_cast 2 E).trans (congrArg (fun z : ℕ => (z : ZMod M))
      (by decide +kernel : powMod 2 E M = target))
  have pz := (ZMod.natCast_eq_natCast_iff _ _ M).mpr power
  push_cast at pz
  have unitEq : gen^(5*b*x) = gen^(5*E) := by
    apply Units.ext
    change (gen : ZMod M)^(5*b*x) = (gen : ZMod M)^(5*E)
    rw [val_gen, Nat.mul_comm (5*b) x, pow_mul (2 : ZMod M) x (5*b), px,
      Nat.mul_comm 5 E, pow_mul (2 : ZMod M) E 5, targetEq]
    exact pz
  have ex := pow_eq_pow_iff_modEq.mp unitEq
  rw [gen_order] at ex
  have cop : ¬61 ∣ b := by
    intro bad
    have left : 61 ∣ 5*b*x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right bad 5) x
    have right := Nat.ModEq.of_dvd (by decide +kernel : 61 ∣ period) ex
    exact (by decide +kernel : ¬0 ≡ 5*E [MOD 61]) ((Nat.modEq_zero_iff_dvd.mpr left).symm.trans right)
  obtain ⟨cancel,logarithm,checkedRow⟩ := row pos cap cop
  have reduced := Nat.ModEq.of_dvd (by decide +kernel : T ∣ period) ex
  have remainder := Nat.ModEq.cancel_left_of_coprime cancel (reduced.trans logarithm.symm)
  change x%T = candidateExp b%T at remainder
  have hr : candidateExp b < T := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hr] at remainder
  have decomp : candidateExp b + T*(x/T) = x := remainder ▸ Nat.mod_add_div x T
  have idx : x/T < 60 := (Nat.div_lt_iff_lt_mul (by decide : 0<T)).mpr xlt
  have no := walk_sound checkedRow idx
  rw [decomp] at no
  change ((2 : ℕ) : ZMod M)^x = (q : ZMod M) at px
  have val := congrArg ZMod.val px
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (small.trans_lt (by decide : limit < M))] at val
  exact small.not_gt (val ▸ no)

/-- The 61-adic residue of a length-at-least-eighteen geometric sum cannot
come from the indicated power of a base at most ten to the seventeenth. -/
theorem low_root_transfer_of_balance {q b G : ℕ} (pos : 0 < b) (cap : b ≤ 2193)
    (small : q ≤ 10^17) (geom : 60*G+1 ≡ 0 [MOD 61^18])
    (power : q^(5*b) ≡ G^5 [MOD 61^18]) : False := by
  have div : M ∣ 61^18 := by decide +kernel
  have hg : 60*G+1 ≡ 60*target+1 [MOD M] := (Nat.ModEq.of_dvd div geom).trans
    (by decide +kernel : 0 ≡ 60*target+1 [MOD M])
  have unique := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : M.gcd 60 = 1)
    (hg.add_right_cancel' 1)
  exact exclude pos cap small ((Nat.ModEq.of_dvd div power).trans (unique.pow 5))

/-- Specialization when the exponent is already known to be prime to 61. -/
theorem low_root_transfer {q b G : ℕ} (pos : 0 < b) (cap : b ≤ 2193) (_cop : ¬61 ∣ b)
    (small : q ≤ 10^17) (geom : 60*G+1 ≡ 0 [MOD 61^18])
    (power : q^(5*b) ≡ G^5 [MOD 61^18]) : False :=
  low_root_transfer_of_balance pos cap small geom power

/-- At every length at least eighteen the actual geometric sum meets the
balance condition. This also covers exponents divisible by 61. -/
theorem geometric_sum_low_root_transfer {q b n : ℕ} (length : 18 ≤ n)
    (pos : 0 < b) (cap : b ≤ 2193) (small : q ≤ 10^17)
    (power : q^(5*b) ≡ ((61^n-1)/60)^5 [MOD 61^18]) : False := by
  have positive := Nat.one_le_pow n 61 (by decide)
  have div : 60 ∣ 61^n-1 := (Nat.modEq_iff_dvd' positive).mp
    (by simpa using ((by decide : 1 ≡ 61 [MOD 60]).pow n))
  have eq : 60*((61^n-1)/60)+1 = 61^n := by
    rw [Nat.mul_comm 60, Nat.div_mul_cancel div]
    omega
  apply low_root_transfer_of_balance pos cap small _ power
  rw [eq]
  exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 61 length)

end OddPerfect.FiveThirds.LowRootTransfer
