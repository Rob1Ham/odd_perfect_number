module

public import OddPerfect.FiveThirdsReturnOrders
import OddPerfect.ReciprocalValuation
import Mathlib.FieldTheory.Finite.Basic
import all OddPerfect.FiveThirdsReturnRoots

/-!
# Half-order valuations for the recurring five-thirds prefix

BRANCH_MAP: ROOT (five-thirds).
Closure: Certified valuation ceilings for u, x, y at 29 and 251 can force
the remaining large component to supply a prime power that these bases cannot.
-/

public section

namespace OddPerfect.FiveThirds

open Mathlib.Tactic.Primality

/-- Check the generator's period and all its residues in the quotient intervals
that intersect the proposed range. -/
private def orbitCertificate (m g d lo hi : ℕ) (eligible : ℕ → Bool) : Bool :=
  (powMod g d m == 1) && (List.range d).all fun i =>
    let r := powMod g i m
    (i == 0 || r != 1) && (List.range (hi/m + 1 - lo/m)).all fun j =>
      let z := (lo/m + j)*m + r
      !(decide (lo ≤ z ∧ z ≤ hi) && eligible z)

private theorem exclude_root {m g d lo hi z : ℕ} [NeZero m] [IsCyclic (ZMod m)ˣ]
    (hm : 1 < m) (hd : d ≠ 0) (hz : 1 < z) (hlo : lo ≤ z) (hhi : z ≤ hi)
    (eligible : ℕ → Bool) (hel : eligible z = true)
    (hcert : orbitCertificate m g d lo hi eligible = true) : ¬m ∣ z^d-1 := by
  rw [orbitCertificate, Bool.and_eq_true, beq_iff_eq] at hcert
  obtain ⟨hperiod,horbit⟩ := hcert
  have H (i : ℕ) (hi : i<d) := List.all_eq_true.mp horbit i (List.mem_range.mpr hi)
  intro hdiv
  have hpow : (z : ZMod m)^d = 1 := by
    have he := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < z))).mpr hdiv
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ m).mpr he.symm
  have hgpow : (g : ZMod m)^d = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod _ m, ← powMod_def, hperiod, Nat.cast_one]
  let v := (IsUnit.of_pow_eq_one hgpow hd).unit
  let u := (IsUnit.of_pow_eq_one hpow hd).unit
  have hv : (v : ZMod m) = g := IsUnit.unit_spec _
  have hu : (u : ZMod m) = z := IsUnit.unit_spec _
  have hvg : v^d = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,hv,Units.val_one] using hgpow)
  have huz : u^d = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,hu,Units.val_one] using hpow)
  have hval (i : ℕ) : ((v^i : (ZMod m)ˣ) : ZMod m).val = powMod g i m := by
    rw [Units.val_pow_eq_pow_val,hv,← Nat.cast_pow,ZMod.val_natCast,powMod_def]
  have horder : orderOf v = d := by
    have hle := orderOf_le_of_pow_eq_one (Nat.pos_of_ne_zero hd) hvg
    by_contra! hne
    have ha := (Bool.and_eq_true_iff.mp (H _ (lt_of_le_of_ne hle hne))).1
    have hpos := orderOf_pos v
    have hone : powMod g (orderOf v) m = 1 := by
      rw [← hval, pow_orderOf_eq_one, Units.val_one, ZMod.val_one'' hm.ne']
    simp [hone, hpos.ne'] at ha
  obtain ⟨i,hiord,hiv⟩ := power_cover huz horder
  have he : powMod g i m = z % m := by rw [← hval,hiv,hu,ZMod.val_natCast]
  have ha := (Bool.and_eq_true_iff.mp (H i hiord)).2
  have hjlo := Nat.div_le_div_right (c:=m) hlo
  have hjhi := Nat.div_le_div_right (c:=m) hhi
  let j := z/m - lo/m
  have hj : j < hi/m+1-lo/m := by dsimp [j]; omega
  have hq : lo/m+j = z/m := by dsimp [j]; omega
  have zval : (lo/m+j)*m + powMod g i m = z := by
    rw [hq,he,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have hn := List.all_eq_true.mp ha j (List.mem_range.mpr hj)
  simp only [zval,decide_eq_true (And.intro hlo hhi),hel,Bool.true_and,Bool.not_true,Bool.false_eq_true] at hn

private def fiveModSix (z : ℕ) : Bool := decide (z%6=5)

private def smallPrimeFilter (z : ℕ) : Bool :=
  decide (z%6=5 ∧ ¬7∣z ∧ ¬11∣z ∧ ¬1439∣z)

private theorem valuation_bound {q k d z lo hi g : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : d ≠ 0) (hz : 1 < z) (hlo : lo ≤ z) (hhi : z ≤ hi)
    (eligible : ℕ → Bool) (hel : eligible z = true)
    (hcert : orbitCertificate (q^(k+1)) g d lo hi eligible = true) :
    (z^d-1).factorization q ≤ k := by
  have hm := one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero k)
  let : NeZero (q^(k+1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let := ZMod.isCyclic_units_of_prime_pow q hq hq2 (k+1)
  have havoid := exclude_root hm hd hz hlo hhi eligible hel hcert
  have hpow := one_lt_pow₀ hz hd
  rw [hq.pow_dvd_iff_le_factorization (by omega)] at havoid
  omega

set_option maxRecDepth 4000 in
private theorem certificate_29_u :
    orbitCertificate (29^(2+1)) 17897 14 5794131 5806242 fiveModSix = true := by
  decide +kernel

/-- The 29-adic valuation of the half-order term on the u-range. -/
theorem prefix_u_valuation_29 {z : ℕ} (hlo : 5794131 ≤ z) (hhi : z ≤ 5806242)
    (h6 : z % 6 = 5) : (z^14-1).factorization 29 ≤ 2 := by
  exact valuation_bound (by norm_num) (by decide) (by decide) (by omega)
    hlo hhi fiveModSix (decide_eq_true h6) certificate_29_u

set_option maxRecDepth 4000 in
private theorem certificate_29_x :
    orbitCertificate (29^(8+1)) 430099398783 14 2 24999999999 fiveModSix = true := by
  decide +kernel

/-- The 29-adic valuation of the half-order term on the x-range. -/
theorem prefix_x_valuation_29 {z : ℕ} (hz : 1 < z) (hhi : z < 25000000000)
    (h6 : z % 6 = 5) : (z^14-1).factorization 29 ≤ 8 := by
  exact valuation_bound (by norm_num) (by decide) (by decide) hz
    (by omega) (by omega) fiveModSix (decide_eq_true h6) certificate_29_x

set_option maxRecDepth 4000 in
private theorem certificate_29_y :
    orbitCertificate (29^(21+1)) 80714122502648854814321623392006 14 2 19999999999999999999999999999999 fiveModSix = true := by
  decide +kernel

/-- The 29-adic valuation of the half-order term on the y-range. -/
theorem prefix_y_valuation_29 {z : ℕ} (hz : 1 < z) (hhi : z < 20000000000000000000000000000000)
    (h6 : z % 6 = 5) : (z^14-1).factorization 29 ≤ 21 := by
  exact valuation_bound (by norm_num) (by decide) (by decide) hz
    (by omega) (by omega) fiveModSix (decide_eq_true h6) certificate_29_y

set_option maxRecDepth 4000 in
private theorem certificate_251_u :
    orbitCertificate (251^(1+1)) 10829 125 5794131 5806242 smallPrimeFilter = true := by
  decide +kernel

/-- The 251-adic valuation of the half-order term on the u-range. -/
theorem prefix_u_valuation_251 {z : ℕ} (hprime : z.Prime) (hlo : 5794131 ≤ z) (hhi : z ≤ 5806242)
    (h6 : z % 6 = 5) : (z^125-1).factorization 251 ≤ 1 := by
  have hoff {a : ℕ} (ha : 1 < a) (haz : a < z) : ¬ a ∣ z := by
    intro h
    rcases hprime.eq_one_or_self_of_dvd a h with h | h <;> omega
  have hel : smallPrimeFilter z = true :=
    decide_eq_true ⟨h6,hoff (by decide) (by omega),hoff (by decide) (by omega),hoff (by decide) (by omega)⟩
  exact valuation_bound (by norm_num) (by decide) (by decide) (by omega)
    hlo hhi smallPrimeFilter hel certificate_251_u

set_option maxRecDepth 4000 in
private theorem certificate_251_x :
    orbitCertificate (251^(5+1)) 1152755201240 125 2 24999999999 fiveModSix = true := by
  decide +kernel

/-- The 251-adic valuation of the half-order term on the x-range. -/
theorem prefix_x_valuation_251 {z : ℕ} (hz : 1 < z) (hhi : z < 25000000000)
    (h6 : z % 6 = 5) : (z^125-1).factorization 251 ≤ 5 := by
  exact valuation_bound (by norm_num) (by decide) (by decide) hz
    (by omega) (by omega) fiveModSix (decide_eq_true h6) certificate_251_x

set_option maxRecDepth 4000 in
private theorem certificate_251_y :
    orbitCertificate (251^(14+1)) 14724092749500668301365646169149308 125 2 19999999999999999999999999999999 fiveModSix = true := by
  decide +kernel

/-- The 251-adic valuation of the half-order term on the y-range. -/
theorem prefix_y_valuation_251 {z : ℕ} (hz : 1 < z) (hhi : z < 20000000000000000000000000000000)
    (h6 : z % 6 = 5) : (z^125-1).factorization 251 ≤ 14 := by
  exact valuation_bound (by norm_num) (by decide) (by decide) hz
    (by omega) (by omega) fiveModSix (decide_eq_true h6) certificate_251_y

/-- The congruence and interval alone permit a second copy of 251.
The composite witness is 1439 times 4027. -/
theorem prefix_u_251_composite_witness :
    5794131 ≤ (5794853 : ℕ) ∧ 5794853 ≤ (5806242 : ℕ) ∧ (5794853 : ℕ) % 6 = 5 ∧
    (5794853 : ℕ) = 1439 * 4027 ∧ 251^2 ∣ (5794853 : ℕ)^125 - 1 := by
  decide +kernel

open ArithmeticFunction

/-- The residue-one case contributes exactly the length valuation. Otherwise
an even-exponent component contributes at most its half-order base valuation
plus its length valuation. -/
theorem prefix_component_weight_le {p q a e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqodd : Odd q) (ha : 2*a = q-1) (he : Even e) :
    (sigma 1 (p^e)).factorization q ≤
      (if p%q=1 then 0 else (p^a-1).factorization q) + (e+1).factorization q := by
  let : Fact q.Prime := ⟨hq⟩
  by_cases h1 : p%q=1
  · have hc : p ≡ 1 [MOD q] := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hq.one_lt] using h1
    have hd := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
    rw [ite_eq_left h1,zero_add,sigma_factorization_of_dvd_pred hq hqodd hp hd]
  rw [ite_eq_right h1]
  by_cases hs : q ∣ sigma 1 (p^e)
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd hs]
    exact Nat.zero_le _
  have hn : (p : ZMod q) ≠ 1 := by
    intro H
    have hv := congrArg ZMod.val H
    rw [ZMod.val_natCast, ZMod.val_one'' hq.ne_one] at hv
    exact h1 hv
  rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff hp hq,ite_eq_right hn] at hs
  have hz : (p : ZMod q) ≠ 0 := by
    intro H
    rw [H,orderOf_zero,zero_dvd_iff] at hs
    omega
  have ho : Odd (orderOf (p : ZMod q)) := he.add_one.of_dvd_nat hs
  have hgroup : orderOf (p : ZMod q) ∣ 2*a := ha ▸ ZMod.orderOf_dvd_card_sub_one hz
  have hh := ho.coprime_two_right.dvd_of_dvd_mul_left hgroup
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hh
  have hc : p^a ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    simpa only [Nat.cast_pow,Nat.cast_one] using hpow)
  have hgt : 1 < p^a := one_lt_pow₀ hp.one_lt (by have := hq.one_lt; omega)
  have hroot := (Nat.modEq_iff_dvd' hgt.le).mp hc.symm
  have hnd : ¬q ∣ p^a := by
    intro H
    have hv := Nat.dvd_sub H hroot
    rw [show p^a-(p^a-1)=1 by omega] at hv
    exact hq.not_dvd_one hv
  have hv := Nat.multiplicity_pow_sub_pow hqodd hgt hroot hnd (n:=e+1) (Nat.succ_ne_zero e)
  simp only [one_pow,Nat.multiplicity_eq_factorization hq] at hv
  have hgeo : sigma 1 (p^e) * (p-1) = p^(e+1)-1 := by
    rw [sigma_one_apply_prime_pow hp]
    exact geom_sum_mul_of_one_le hp.one_lt.le _
  have hdvd : sigma 1 (p^e) ∣ (p^a)^(e+1)-1 := by
    rw [← pow_mul]
    exact (hgeo ▸ dvd_mul_right (sigma 1 (p^e)) (p-1)).trans
      (Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_left _ _))
  have hbig := one_lt_pow₀ hgt (Nat.succ_ne_zero e)
  have hvle := (Nat.factorization_le_iff_dvd (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'
    (Nat.ne_of_gt (Nat.sub_pos_of_lt hbig))).mpr hdvd q
  rwa [hv] at hvle

end OddPerfect.FiveThirds
