module

public import Mathlib.Data.Nat.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

/-!
# Small representatives of roots modulo powers of 21491

BRANCH_MAP: A1.
Closure: at bounded largest prime, eliminate the case of a nontrivial base term
contributing four copies or more.

The unit group modulo each odd prime power is cyclic. We certify the order of an
explicit unit by checking its complete orbit. Every unit killed by that order
belongs to the same subgroup. The bounds below therefore apply to all integers
in the stated ranges, including those congruent to one modulo 21491.
-/

namespace OddPerfect.FiveThirds

open Mathlib.Tactic.Primality

/-- Test a consecutive run of powers, starting with its first residue. -/
private def scan (m g bound : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, x => decide (bound < x) && scan m g bound n (x * g % m)

private theorem scan_sound {m g bound n i j : ℕ}
    (h : scan m g bound n (g^i % m) = true) (hj : j < n) :
    bound < g^(i+j) % m := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hx, hrest⟩
    cases j with
    | zero => simpa using hx
    | succ j =>
      rw [Nat.mod_mul_mod, ← pow_succ] at hrest
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using ih hrest (by omega : j < n)

/-- The powers with exponents 1 through 10744 in blocks of at most 100. -/
private def orbitTest (m g bound : ℕ) : Bool :=
  (List.range 108).all fun k =>
    scan m g bound (min 100 (10744 - 100*k)) (powMod g (100*k+1) m)

private theorem orbitTest_sound {m g bound i : ℕ} (tested : orbitTest m g bound = true)
    (hi : 0 < i) (hlt : i < 10745) : bound < g^i % m := by
  let k := (i-1)/100
  let j := (i-1)%100
  have hj : j < 100 := Nat.mod_lt _ (by decide)
  have hi' : 100*k+1+j = i := by
    have := Nat.div_add_mod (i-1) 100
    dsimp [k,j]
    omega
  have hk : k < 108 := by omega
  have h := List.all_eq_true.mp tested k (List.mem_range.mpr hk)
  change scan m g bound (min 100 (10744 - 100*k)) (powMod g (100*k+1) m) = true at h
  rw [powMod_def] at h
  have hj' : j < min 100 (10744 - 100*k) := lt_min hj (by omega)
  simpa only [hi'] using scan_sound h hj'

private theorem power_cover {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {u g : G} {n : ℕ} (hu : u^n = 1) (hg : orderOf g = n) :
    ∃ i < n, g^i = u := by
  classical
  have inc : Subgroup.zpowers u ≤ Subgroup.zpowers g := by
    apply IsCyclic.subgroup_le_iff_card_dvd.mpr
    rw [Nat.card_zpowers, Nat.card_zpowers, hg]
    exact orderOf_dvd_of_pow_eq_one hu
  obtain ⟨i, hi, hpow⟩ := Finset.mem_image.mp
    (mem_zpowers_iff_mem_range_orderOf.mp (inc (Subgroup.mem_zpowers u)))
  exact ⟨i, hg ▸ Finset.mem_range.mp hi, hpow⟩

private theorem exclude_small_root {m g bound p : ℕ} [NeZero m] [IsCyclic (ZMod m)ˣ]
    (hm : bound < m) (hperiod : powMod g 10745 m = 1) (tested : orbitTest m g bound = true)
    (hp : 1 < p) (hbound : p ≤ bound) : ¬ m ∣ p^10745-1 := by
  intro hd
  have hpow : (p : ZMod m)^10745 = 1 := by
    have hd' := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < p))).mpr hd
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ m).mpr hd'.symm
  have period : (g : ZMod m)^10745 = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod _ m, ← powMod_def, hperiod, Nat.cast_one]
  let v := (IsUnit.of_pow_eq_one period (by decide)).unit
  let u := (IsUnit.of_pow_eq_one hpow (by decide)).unit
  have hv : (v : ZMod m) = g := IsUnit.unit_spec _
  have hu : (u : ZMod m) = p := IsUnit.unit_spec _
  have hvpow : v^10745 = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val, hv, Units.val_one] using period)
  have hupow : u^10745 = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val, hu, Units.val_one] using hpow)
  have hev (i : ℕ) : ((v^i : (ZMod m)ˣ) : ZMod m).val = g^i % m := by
    rw [Units.val_pow_eq_pow_val, hv, ← Nat.cast_pow, ZMod.val_natCast]
  have hone : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
  have hvorder : orderOf v = 10745 := by
    have hle := orderOf_le_of_pow_eq_one (by decide : 0 < 10745) hvpow
    by_contra! hne
    have hgap := orbitTest_sound tested (orderOf_pos v) (by omega : orderOf v < 10745)
    rw [← hev, pow_orderOf_eq_one, Units.val_one, hone] at hgap
    omega
  obtain ⟨i, hi, heq⟩ := power_cover hupow hvorder
  have he : g^i % m = p := by
    rw [← hev, heq, hu, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt hbound hm)]
  cases i with
  | zero => simp only [pow_zero, Nat.mod_eq_of_lt (by omega : 1 < m)] at he; omega
  | succ i =>
    have hgap := orbitTest_sound tested (Nat.succ_pos i) hi
    exact (Nat.not_lt_of_ge hbound) (he ▸ hgap)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 5000000 in
private theorem third_orbit : orbitTest (21491^3) 3129235760294 12000000 = true := by
  decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 5000000 in
private theorem fourth_orbit : orbitTest (21491^4) 46277672582480696 7000000000000 = true := by
  decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 5000000 in
private theorem ninth_orbit :
    orbitTest (21491^9) 845578677919427788248231654202563788505 (10^31) = true := by
  decide +kernel

private theorem return_cyclic (k : ℕ) : IsCyclic (ZMod (21491^k))ˣ :=
  ZMod.isCyclic_units_of_prime_pow 21491 (by norm_num) (by decide) k

set_option exponentiation.threshold 10745 in
/-- A base up to twelve million cannot contribute a third copy at half-order. -/
public theorem return_third_power_not_dvd {p : ℕ} (hp : 1 < p) (hbound : p ≤ 12000000) :
    ¬ 21491^3 ∣ p^10745 - 1 := by
  let _ := return_cyclic 3
  exact exclude_small_root (m := 21491^3) (g := 3129235760294) (bound := 12000000) (p := p)
    (by decide) (by decide +kernel) third_orbit hp hbound

set_option exponentiation.threshold 10745 in
/-- No possible prime base up to seven trillion has fourth lift at half-order. -/
public theorem return_fourth_power_not_dvd {p : ℕ} (hp : 1 < p) (hbound : p ≤ 7000000000000) :
    ¬ 21491^4 ∣ p^10745 - 1 := by
  let _ := return_cyclic 4
  exact exclude_small_root (m := 21491^4) (g := 46277672582480696) (bound := 7000000000000) (p := p)
    (by decide) (by decide +kernel) fourth_orbit hp hbound

set_option exponentiation.threshold 10745 in
/-- Below the large-support cutoff, the half-order base term contributes at most eight copies. -/
public theorem return_ninth_power_not_dvd {p : ℕ} (hp : 1 < p) (hbound : p ≤ 10^31) :
    ¬ 21491^9 ∣ p^10745 - 1 := by
  let _ := return_cyclic 9
  exact exclude_small_root (m := 21491^9) (g := 845578677919427788248231654202563788505)
    (bound := 10^31) (p := p) (by decide) (by decide +kernel) ninth_orbit hp hbound

end OddPerfect.FiveThirds
