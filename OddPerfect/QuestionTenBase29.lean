module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Small output primes in Ochem–Zelinsky Question 10

BRANCH_MAP: RELATED. Closure: decide whether 29 can be the smaller prime of a
Question 10 pair in either ordering, over every admissible exponent.

For z = x²+x+1 = p^a r the model Y²=X³+(2x+1)X²+zX has discriminant
−48z² and invariant c₄=16(z−3). For distinct primes p,r equal to 1 mod 3,
it is minimal at every prime. Its conductor belongs to the five integers
3*p*r*2^i (i=0,…,4). The accompanying checker replays Cremona's complete
catalogue for 48*p*r < 50000. The geometric reduction and catalogue
completeness are represented together by the explicit premise below.
-/

public section

namespace OddPerfect.QuestionTen

/-- The numerical consequence of the conductor reduction and Cremona's tables.
It imposes only an upper bound on the invariant of an eligible output. -/
def SmallSupportC4Bound : Prop :=
  ∀ x p r a : ℕ, p.Prime → r.Prime → p ≠ r → p % 3 = 1 → r % 3 = 1 →
    48*p*r < 50000 → 0 < a → x^2+x+1 = p^a*r → 16*(p^a*r-3) ≤ 545342256400

private theorem seven_le {p : ℕ} (hp : p.Prime) (h : p % 3 = 1) : 7 ≤ p := by
  by_contra! hsmall
  interval_cases p <;> norm_num at *

private theorem exp_lt_twelve {p r a : ℕ} (hp : 7 ≤ p) (hr : 7 ≤ r)
    (hc : 16*(p^a*r-3) ≤ 545342256400) : a < 12 := by
  by_contra! ha
  have hpow : 7^12 ≤ p^a := (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) ha)
  have hprod := Nat.mul_le_mul hpow hr
  norm_num at hprod
  omega

private theorem root_eq {x z : ℕ} (h : x^2+x+1 = z) :
    (4*z-3).sqrt = 2*x+1 ∧ (4*z-3).sqrt ^ 2 = 4*z-3 := by
  have hd : 4*z = (2*x+1)*(2*x+1)+3 := by nlinarith [h]
  rw [hd, Nat.add_sub_cancel, Nat.sqrt_eq]
  exact ⟨rfl, pow_two _⟩

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem finite_prime_check : ∀ p : Fin 150, p.val.Prime → p.val % 3 = 1 →
    ∀ r : Fin 150, r.val.Prime → r.val % 3 = 1 → p.val ≠ r.val → 48*p.val*r.val < 50000 →
    ∀ a : Fin 12, 2 ≤ a.val → 16*(p.val^a.val*r.val-3) ≤ 545342256400 →
      let d := 4*(p.val^a.val*r.val)-3
      d.sqrt ^ 2 = d → ¬Nat.Prime ((d.sqrt-1)/2) := by
  decide +kernel

/-- On the catalogue bound no higher exponent can produce a prime input
anywhere in the fifty ordered supports. Hence Question 10 has no such pair. -/
theorem prime_exponent_one_of_small_support (hc : SmallSupportC4Bound)
    {x p r a : ℕ} (hx : x.Prime) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hp3 : p%3 = 1) (hr3 : r%3 = 1) (hlim : 48*p*r < 50000) (ha : 0 < a)
    (hz : x^2+x+1 = p^a*r) : a = 1 := by
  have hcap := hc x p r a hp hr hne hp3 hr3 hlim ha hz
  have hp7 := seven_le hp hp3
  have hr7 := seven_le hr hr3
  have hpr := Nat.mul_le_mul_left (48*p) hr7
  have hrp : 48*7*r ≤ 48*p*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp7)
  have hab := exp_lt_twelve hp7 hr7 hcap
  by_contra hne1
  have hsq := root_eq hz
  have htest := finite_prime_check ⟨p, by omega⟩ hp hp3 ⟨r, by omega⟩ hr hr3 hne hlim
    ⟨a, hab⟩ (by change 2 ≤ a; omega) hcap hsq.2
  change ¬Nat.Prime (((4*(p^a*r)-3).sqrt-1)/2) at htest
  rw [hsq.1, show (2*x+1-1)/2 = x by omega] at htest
  exact htest hx

private theorem finite_base29 : ∀ (i : Fin 12), 0 < i.val → ∀ z ∈ [13^i.val*67, 67^i.val*13],
    (4*z-3).sqrt ^ 2 = 4*z-3 → (4*z-3).sqrt = 59 ∧ i.val = 1 := by
  intro i hi z hz hs
  rcases (show z = 13^i.val*67 ∨ z = 67^i.val*13 by simpa using hz) with rfl | rfl
  · exact (by decide +kernel : ∀ i : Fin 12, 0 < i.val →
      let d := 4*(13^i.val*67)-3
      d.sqrt ^ 2 = d → d.sqrt = 59 ∧ i.val = 1) i hi hs
  · exact (by decide +kernel : ∀ i : Fin 12, 0 < i.val →
      let d := 4*(67^i.val*13)-3
      d.sqrt ^ 2 = d → d.sqrt = 59 ∧ i.val = 1) i hi hs

/-- In either ordering of the two outputs of 29²+29+1, even allowing
composite inputs gives only x=29 and exponent one on the indicated bound. -/
theorem base29_inputs_of_bound (hc : SmallSupportC4Bound) {x a : ℕ} (ha : 0 < a)
    (h : x^2+x+1 = 13^a*67 ∨ x^2+x+1 = 67^a*13) : x = 29 ∧ a = 1 := by
  have hroot {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
      (hp3 : p%3 = 1) (hr3 : r%3 = 1) (hlim : 48*p*r < 50000) (heq : x^2+x+1 = p^a*r)
      (hmem : p^a*r ∈ [13^a*67, 67^a*13]) : x = 29 ∧ a = 1 := by
    have hcap := hc x p r a hp hr hne hp3 hr3 hlim ha heq
    have hab := exp_lt_twelve (seven_le hp hp3) (seven_le hr hr3) hcap
    obtain ⟨hd, hs⟩ := root_eq heq
    obtain ⟨hx, hexp⟩ := finite_base29 ⟨a,hab⟩ ha _ hmem hs
    exact ⟨by omega, hexp⟩
  rcases h with heq | heq
  · exact hroot (by decide : Nat.Prime 13) (by decide : Nat.Prime 67) (by decide)
      (by decide) (by decide) (by decide) heq (by simp)
  · exact hroot (by decide : Nat.Prime 67) (by decide : Nat.Prime 13) (by decide)
      (by decide) (by decide) (by decide) heq (by simp)

/-- The original two equations with smaller input 29 determine the two
primes, so the larger exponent is impossible for any natural companion. -/
theorem no_companion_of_base29 (hc : SmallSupportC4Bound) {x p r a b : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hb : 0 < b) (hab : b < a)
    (hy : 29^2+29+1 = p^b*r) (hx : x^2+x+1 = p^a*r) : False := by
  have hfactor : 13*67 = p^b*r := hy
  have which {q : ℕ} (hq : q.Prime) (hd : q ∣ 13*67) : q = 13 ∨ q = 67 := by
    rcases hq.dvd_mul.mp hd with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)
    · exact .inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)
  have hpairs := which hp (hfactor ▸ dvd_mul_of_dvd_left (dvd_pow_self p hb.ne') r)
  have hrpairs := which hr (hfactor ▸ dvd_mul_left r (p^b))
  have hsame {t q : ℕ} (hq : q.Prime) (hne : ¬q ∣ t) (h : q ∣ t^b*t) : False := by
    rcases hq.dvd_mul.mp h with hpw | hq'
    · exact hne (hq.dvd_of_dvd_pow hpw)
    · exact hne hq'
  rcases hpairs with rfl | rfl <;> rcases hrpairs with rfl | rfl
  · exact hsame (by decide : Nat.Prime 67) (by decide : ¬67 ∣ 13)
      (hfactor ▸ dvd_mul_left 67 13)
  · have := (base29_inputs_of_bound hc (by omega) (.inl hx)).2
    omega
  · have := (base29_inputs_of_bound hc (by omega) (.inr hx)).2
    omega
  · exact hsame (by decide : Nat.Prime 13) (by decide : ¬13 ∣ 67)
      (hfactor ▸ dvd_mul_right 13 67)

end OddPerfect.QuestionTen
