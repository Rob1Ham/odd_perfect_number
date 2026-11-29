module

public import OddPerfect.QuestionTenEvenGap
public import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# A fivefold separation of exponents in Question 10

BRANCH_MAP: RELATED.
Closure: exclude every equal-parity exponent pair with the larger exponent
at most five times the smaller, for every possible pair of prime outputs.
-/
public section
namespace OddPerfect.QuestionTen

private theorem residue_gap {p b : ℕ} {h : ℤ} (hp : p.Prime) (p7 : 7≤p)
    (hh : 0<h) (h6 : h≠6) (sq : (p:ℤ)^b ∣ (h-6)*(h+6)) :
    (p:ℤ)^b≤h+6 := by
  have pp := Nat.prime_iff_prime_int.mp hp
  have nd : ¬ (p:ℤ) ∣ 12 := by
    intro hn
    have hd : p ∣ 12 := by exact_mod_cast hn
    have hle := Nat.le_of_dvd (by decide : 0<12) hd
    interval_cases p <;> norm_num at *
  have split : (p:ℤ)^b∣h-6 ∨ (p:ℤ)^b∣h+6 := by
    by_cases he : (p:ℤ)∣h-6
    · have no : ¬(p:ℤ)∣h+6 := fun h' =>
        nd (by simpa only [show (h+6)-(h-6)=12 by ring] using dvd_sub h' he)
      exact .inl (pp.pow_dvd_of_dvd_mul_right b no sq)
    · exact .inr (pp.pow_dvd_of_dvd_mul_left b he sq)
  rcases split with hm|hm
  · by_cases lt : h<6
    · have hd : (p:ℤ)^b ∣ 6-h := by simpa only [neg_sub] using dvd_neg.mpr hm
      have := Int.le_of_dvd (by omega : 0<6-h) hd
      omega
    · have := Int.le_of_dvd (by omega : 0<h-6) hm
      omega
  · exact Int.le_of_dvd (by omega) hm

/-- The gap argument only needs primality of the repeated output. -/
theorem even_exponent_gap_gt_fivefold {x y p r a b k : ℕ} (hy : 0<y) (hp : p.Prime)
    (p7 : 7≤p) (r3 : 3≤r) (hb : 0<b) (hk : 0<k) (gap : a=b+2*k)
    (larger : x^2+x+1=p^a*r) (smaller : y^2+y+1=p^b*r) : 5*b<a := by
  let P : ℤ := (p:ℤ)^k
  let H : ℤ := (p:ℤ)^b
  let Y : ℤ := 2*(y:ℤ)+1
  have p1 : (1:ℤ)≤p := by exact_mod_cast (show 1≤p by omega)
  have zP : (p:ℤ)≤P := by simpa using (pow_le_pow_right₀ p1 hk : (p:ℤ)^1≤(p:ℤ)^k)
  have zH : (p:ℤ)≤H := by simpa using (pow_le_pow_right₀ p1 hb : (p:ℤ)^1≤(p:ℤ)^b)
  have P7 : 7≤P := by omega
  have H7 : 7≤H := by omega
  have hl : (x:ℤ)^2+x+1=P^2*((y:ℤ)^2+y+1) := by
    have l : (x:ℤ)^2+x+1=(p:ℤ)^a*r := by exact_mod_cast larger
    have s : (y:ℤ)^2+y+1=(p:ℤ)^b*r := by exact_mod_cast smaller
    rw [l,s,gap,pow_add,Nat.mul_comm 2 k,pow_mul]
    dsimp [P]; ring
  obtain ⟨D,h,d0,h0,_,_,ed,eh,bd⟩ :=
    square_quotient_factors (y:=(y:ℤ)) (x:=(x:ℤ)) (P:=P) (by omega) P7 (by positivity) hl
  have g : (y:ℤ)^2+y+1=H*r := by dsimp [H]; exact_mod_cast smaller
  rw [g] at bd
  have hr : (3:ℤ)≤r := by omega
  have rate := mul_le_mul_of_nonneg_right hr (show 0≤H by omega)
  have hg := mul_le_mul_of_nonneg_left (show 1≤h by omega)
    (show 0≤H*(r:ℤ) by positivity)
  have HP : H<P := by nlinarith only [rate,hg,bd,H7]
  have bk : b<k := (pow_lt_pow_iff_right₀ (by omega : 1<(p:ℤ))).mp HP
  obtain ⟨t,eqP⟩ : H∣P := pow_dvd_pow (p:ℤ) bk.le
  have yy : Y^2+3=4*H*r := by dsimp [Y]; nlinarith only [g]
  change h=3*P-2*D*Y at eh
  have sq : H∣(h-6)*(h+6) := by
    refine ⟨t*(3*(h-2*D*Y)+4*h*Y^2)-48*r,?_⟩
    calc
      (h-6)*(h+6) = P*(3*(h-2*D*Y)+4*h*Y^2)-48*H*r := by
        linear_combination (h-2*D*Y)*eh + 4*Y^2*ed - 12*yy
      _ = _ := by rw [eqP]; ring
  have oddp : Odd (p:ℤ) := by exact_mod_cast (hp.odd_of_ne_two (by omega))
  have oh : Odd h := by
    obtain ⟨l,hl⟩ := oddp.pow (n:=k)
    change P=2*l+1 at hl
    exact ⟨3*l-D*Y+1, by rw [eh,hl]; ring⟩
  obtain ⟨v,hv⟩ := oh
  have min := residue_gap hp p7 h0 (by omega) sq
  by_cases big : 10≤H
  · have hh := mul_le_mul_of_nonneg_right hr h0.le
    have scale : H<r*h := by nlinarith only [hh,min,big]
    have strong : H^2<P := by nlinarith only [mul_pos (sub_pos.mpr scale) (show 0<H by omega),bd]
    have powlt : (p:ℤ)^(b*2)<(p:ℤ)^k := by simpa only [pow_mul] using strong
    have := (pow_lt_pow_iff_right₀ (by omega : 1<(p:ℤ))).mp powlt
    omega
  · by_contra! bad
    have b1 : b=1 := by
      by_contra! ne
      have pw : (p:ℤ)^2≤H := pow_le_pow_right₀ p1 (by omega)
      have sq7 := mul_self_le_mul_self (by decide : (0:ℤ)≤7) (show (7:ℤ)≤p by omega)
      nlinarith only [sq7,pw,show H<10 by omega]
    have Hval : H=(p:ℤ) := by simp [H,b1]
    have ps : p=7 := by
      have low : p≤9 := by omega
      interval_cases p <;> norm_num at *
    have k2 : k=2 := by omega
    have P49 : P=49 := by norm_num [P,ps,k2]
    have Hval7 : H=7 := by omega
    have hh := mul_le_mul_of_nonneg_right hr h0.le
    rw [Hval7,P49] at bd
    have cap : 3*h≤7 := by nlinarith only [hh,bd]
    have one : h=1 := by omega
    rw [P49,one] at ed
    by_cases d7 : 7≤D
    · nlinarith only [ed,mul_self_le_mul_self (by decide : (0:ℤ)≤7) d7]
    · nlinarith only [ed,mul_self_le_mul_self d0.le (show D≤6 by omega)]

private theorem excludes_modulus {m x : ℕ} (hm : 0<m)
    (tab : ∀ t : Fin m, ¬m∣t.val^2+t.val+1) : ¬m∣x^2+x+1 := by
  have eq := Nat.mod_modEq x m
  have cong := ((eq.pow 2).add eq).add (Nat.ModEq.refl 1)
  exact fun hd => tab ⟨x%m,Nat.mod_lt _ hm⟩ ((cong.dvd_iff (dvd_refl m)).mpr hd)

/-- Every pair in Question 10 with an even exponent difference satisfies
a > 5b, for all output primes and with no input or catalogue bound. -/
theorem question_ten_even_gap {x y p r a b : ℕ} (hy : 0<y) (hp : p.Prime) (hr : r.Prime)
    (hb : 0<b) (ba : b<a) (parity : Even (a-b))
    (larger : x^2+x+1=p^a*r) (smaller : y^2+y+1=p^b*r) : 5*b<a := by
  obtain ⟨k,hk⟩ := parity
  have d2 : p^2 ∣ x^2+x+1 := larger ▸ (pow_dvd_pow p (by omega : 2≤a)).trans (dvd_mul_right ..)
  have p7 : 7≤p := by
    by_contra! low
    have tab : ∀ t : Fin 7, t.val.Prime → t.val=2 ∨ t.val=3 ∨ t.val=5 := by decide
    rcases tab ⟨p,low⟩ hp with rfl|rfl|rfl
    · exact excludes_modulus (m:=4) (by decide) (by decide) d2
    · exact excludes_modulus (m:=9) (by decide) (by decide) d2
    · exact excludes_modulus (m:=25) (by decide) (by decide) d2
  have r3 : 3≤r := by
    have := hr.two_le
    by_contra! low
    have r2 : r=2 := by omega
    have hd : r∣x^2+x+1 := larger ▸ dvd_mul_left ..
    exact excludes_modulus (m:=2) (by decide) (by decide) (r2 ▸ hd)
  exact even_exponent_gap_gt_fivefold hy hp p7 r3 hb (show 0<k by omega) (by omega) larger smaller

end OddPerfect.QuestionTen
