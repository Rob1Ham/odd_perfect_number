module

public import OddPerfect.FiveThirdsCofactor
import OddPerfect.Cuts
import Mathlib.Tactic.Ring

/-!
# The next forced prime in a constructive five-thirds search

BRANCH_MAP: ROOT (five-thirds).
Closure: In any positive witness, a reduced denominator forces a prime in the
unselected cofactor. Moving its full prime power into the selected part strictly
decreases the cofactor. Reaching residual index one yields an odd perfect number.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction

/-- The remaining index after selecting the full prime powers in s. -/
@[expose] def witnessResidualIndex (s : ℕ) : ℚ := ((5*s : ℕ) : ℚ)/((3*sigma 1 s : ℕ) : ℚ)

/-- The residual target is exactly the abundancy of the coprime complement. -/
theorem witness_residual_index {s t : ℕ} (hs : 0<s) (ht : 0<t) (hc : s.Coprime t)
    (h : 3*sigma 1 (s*t)=5*(s*t)) : witnessResidualIndex s = (sigma 1 t : ℚ)/t := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at h
  unfold witnessResidualIndex
  have hden : (0 : ℚ) < ((3*sigma 1 s : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos (by decide) (sigma_pos 1 _ hs.ne')
  rw [div_eq_div_iff hden.ne' (by exact_mod_cast ht.ne')]
  exact_mod_cast (show (5*s)*t = sigma 1 t*(3*sigma 1 s) by linarith)

/-- An exact representation of the residual target by a reduced positive
fraction forces its denominator into the unselected cofactor. -/
theorem witness_forced_denominator {s t a b : ℕ} (hs : 0<s) (ht : 1<t) (hc : s.Coprime t)
    (h : 3*sigma 1 (s*t)=5*(s*t)) (hab : a.Coprime b) (hb : 0<b)
    (hr : a*(3*sigma 1 s)=b*(5*s)) :
    b*sigma 1 t=a*t ∧ b<a ∧ 3*a≤5*b ∧ 1<b ∧ b ∣ t ∧ s.Coprime b := by
  have hσ := sigma_pos 1 _ hs.ne'
  have hres : b*sigma 1 t=a*t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0<3) hσ)
    calc
      (3*sigma 1 s)*(b*sigma 1 t) = b*(3*sigma 1 (s*t)) := by
        rw [isMultiplicative_sigma.map_mul_of_coprime hc]; ring
      _ = b*(5*(s*t)) := congrArg (b*·) h
      _ = a*(3*sigma 1 s)*t := by rw [hr]; ring
      _ = (3*sigma 1 s)*(a*t) := by ring
  have hlo : b<a := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_lt_mul_of_pos_left (self_lt_sigma_of_one_lt ht) hb).trans_eq hres)
  have hprefix : s ≤ sigma 1 s := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hupper : (3*a)*s ≤ (5*b)*s := calc
    (3*a)*s = a*(3*s) := by ring
    _ ≤ a*(3*sigma 1 s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprefix)
    _ = b*(5*s) := hr
    _ = (5*b)*s := by ring
  have hua : 3*a≤5*b := by
    by_contra! hw
    exact hupper.not_gt (Nat.mul_lt_mul_of_pos_right hw hs)
  have hd : b ∣ t := hab.symm.dvd_of_dvd_mul_left (hres ▸ dvd_mul_right b _)
  exact ⟨hres,hlo,hua,by omega,hd,hc.coprime_dvd_right hd⟩

/-- The least prime of the denominator has a positive even exact exponent in
the witness. Its prime-to-p complement is strictly smaller, and the enlarged
prefix is again coprime to that complement and satisfies the same balance. -/
theorem witness_forced_prime_step {s t a b : ℕ} (hs : 0<s) (ht : 1<t) (hc : s.Coprime t)
    (h : 3*sigma 1 (s*t)=5*(s*t)) (hab : a.Coprime b) (hb : 0<b)
    (hr : a*(3*sigma 1 s)=b*(5*s)) :
    let p := b.minFac
    let e := t.factorization p
    let r := ordCompl[p] t
    p.Prime ∧ p ∣ t ∧ ¬p ∣ s ∧ 0<e ∧ Even e ∧ 0<r ∧ r<t ∧ ¬p ∣ r ∧
      t=p^e*r ∧ (s*p^e).Coprime r ∧ 3*sigma 1 ((s*p^e)*r)=5*((s*p^e)*r) := by
  let p := b.minFac
  let e := t.factorization p
  let r := ordCompl[p] t
  obtain ⟨_,_,_,hgt,hd,_⟩ := witness_forced_denominator hs ht hc h hab hb hr
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpt : p ∣ t := (Nat.minFac_dvd b).trans hd
  have hps : ¬p ∣ s := by
    intro hps
    have hg := Nat.dvd_gcd hps hpt
    rw [hc.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have ht0 : 0<t := by omega
  have he : 0<e := hp.factorization_pos_of_dvd ht0.ne' hpt
  have hrt : r ∣ t := Nat.ordCompl_dvd t _
  have hsplit : p^e*r=t := Nat.ordProj_mul_ordCompl_eq_self t p
  have hrpos : 0<r := Nat.ordCompl_pos p ht0.ne'
  have hlt : r<t := by
    rw [←hsplit]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt he.ne') hrpos
  have heven := Nat.isSquare_iff_even_factorization.mp
    (FiveThirdsCofactor.witness_shape (Nat.mul_pos hs ht0) h).2.1 p hp
  rw [Nat.factorization_mul hs.ne' ht0.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hps, zero_add] at heven
  have hcop : (s*p^e).Coprime r := (hc.coprime_dvd_right hrt).mul_left
    ((Nat.coprime_ordCompl hp ht0.ne').pow_left e)
  exact ⟨hp,hpt,hps,he,heven,hrpos,hlt,Nat.not_dvd_ordCompl hp ht0.ne',hsplit.symm,hcop,
    by
      change 3*sigma 1 ((s*p^e)*r)=5*((s*p^e)*r)
      rw [show (s*p^e)*r=s*t by rw [Nat.mul_assoc,hsplit]]
      exact h⟩

/-- The automatically reduced numerator and denominator satisfy the exact
integer relation required by the forced-prime step. -/
theorem witness_residual_fraction {s : ℕ} (hs : 0<s) :
    let q := witnessResidualIndex s
    q.num.natAbs*(3*sigma 1 s) = q.den*(5*s) := by
  let q := witnessResidualIndex s
  have hn : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ha : (q.num.natAbs : ℤ) = q.num := by
    rw [Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr hn)]
  have ha' : (q.num.natAbs : ℚ) = q.num := calc
    (q.num.natAbs : ℚ) = ((q.num.natAbs : ℤ) : ℚ) := (Int.cast_natCast _).symm
    _ = _ := congrArg (fun z : ℤ => (z : ℚ)) ha
  have hr : (q.num.natAbs : ℚ)/q.den = ((5*s : ℕ) : ℚ)/((3*sigma 1 s : ℕ) : ℚ) := by
    rw [ha',Rat.num_div_den]
    rfl
  have hden := Nat.mul_pos (by decide : 0<3) (sigma_pos 1 _ hs.ne')
  have hrel := (div_eq_div_iff (by exact_mod_cast q.den_nz) (by exact_mod_cast hden.ne')).mp hr
  change q.num.natAbs*(3*sigma 1 s) = q.den*(5*s)
  rw [Nat.mul_comm q.den]
  exact_mod_cast hrel

/-- Choosing the least prime in the denominator needs only the chosen prefix;
the unknown true complement supplies every copy of this denominator. -/
theorem witness_canonical_denominator {s t : ℕ} (hs : 0<s) (ht : 1<t) (hc : s.Coprime t)
    (h : 3*sigma 1 (s*t)=5*(s*t)) :
    let b := (witnessResidualIndex s).den
    1<b ∧ b ∣ t ∧ s.Coprime b ∧ b.minFac.Prime ∧ b.minFac ∣ t := by
  let q := witnessResidualIndex s
  obtain ⟨_,_,_,hb,hd,hc'⟩ := witness_forced_denominator hs ht hc h q.reduced
    (Nat.pos_of_ne_zero q.den_nz) (witness_residual_fraction hs)
  exact ⟨hb,hd,hc',Nat.minFac_prime hb.ne',(Nat.minFac_dvd _).trans hd⟩

/-- In an actual positive completion the terminal target occurs exactly when
the entire cofactor has been consumed. -/
theorem witness_residual_one_iff {s t : ℕ} (hs : 0<s) (ht : 0<t) (hc : s.Coprime t)
    (h : 3*sigma 1 (s*t)=5*(s*t)) : witnessResidualIndex s = 1 ↔ t=1 := by
  rw [witness_residual_index hs ht hc h, div_eq_iff (by exact_mod_cast ht.ne'), one_mul]
  constructor
  · intro hh
    have he : sigma 1 t = t := by exact_mod_cast hh
    by_contra hn
    exact (self_lt_sigma_of_one_lt (by omega : 1<t)).ne he.symm
  · rintro rfl
    simp

/-- A terminal residual index is equivalent to obtaining an odd perfect number
with five occurring exactly once, via Weiner's five-thirds criterion. -/
theorem witness_terminal_iff {s : ℕ} (hs : 0<s) :
    witnessResidualIndex s = 1 ↔ Odd (5*s) ∧ (5*s).Perfect ∧ ¬5 ∣ s := by
  rw [←FiveThirdsCofactor.weiner_iff hs]
  have hden : (0 : ℚ) < ((3*sigma 1 s : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos (by decide) (sigma_pos 1 _ hs.ne')
  rw [witnessResidualIndex, div_eq_iff hden.ne', one_mul, eq_comm]
  exact_mod_cast Iff.rfl

end OddPerfect.FiveThirds
