module

public import OddPerfect.FiveThirdsCofactor
import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Primality.Lucas

/-!
# Odd squares passing arbitrarily precise five-thirds congruences

BRANCH_MAP: ROOT. Use explicit nonwitnesses to refute the claim that a fixed
congruence modulo a power of 30 can certify five-thirds abundancy, even for
odd squares with exactly two prime bases. Each precision has its own exponent.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- The exact positive defect in the two-prime family. -/
theorem local_lift_defect (e : ℕ) :
    3*sigma 1 (3^4*61^e)<5*(3^4*61^e) ∧
    20*(5*(3^4*61^e)-3*sigma 1 (3^4*61^e))=719*61^e+121 := by
  have prime61 : Nat.Prime 61 := by decide
  have fixed : sigma 1 (3^4)=121 := (sigma_one_apply_prime_pow (i:=4) Nat.prime_three).trans (by decide)
  have hc : Nat.Coprime (3^4) (61^e) := (by decide : Nat.Coprime (3^4) 61).pow_right e
  have hg : sigma 1 (61^e)*60+1=61*61^e := by
    rw [sigma_one_apply_prime_pow prime61,mul_comm 61]
    exact (geom_sum_mul_add 60 (e+1)).trans (pow_succ 61 e)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,fixed,show (3:ℕ)^4=81 by decide]
  omega

/-- Terms beyond the linear one are divisible by the square of the increment. -/
private theorem power_linear_remainder (z n : ℕ) :
    ∃ w : ℕ, (1+z)^n=1+n*z+z^2*w := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨w*(1+z)+n,by rw [pow_succ,hw]; ring⟩

private def scale (n : ℕ) := 18000*30^n
private def period (n : ℕ) := 300*30^n

private theorem scale_succ (n : ℕ) : scale (n+1)=scale n*30 := by simp [scale,pow_succ,mul_assoc]
private theorem period_succ (n : ℕ) : period (n+1)=period n*30 := by simp [period,pow_succ,mul_assoc]

set_option exponentiation.threshold 400 in
/-- The chosen period advances one digit at every precision. -/
private theorem period_digit (n : ℕ) :
    ∃ u : ℕ, 61^(period n)=1+scale n*u ∧ u≡1 [MOD 30] := by
  induction n with
  | zero =>
    exact ⟨(61^300-1)/18000,by decide +kernel,by decide +kernel⟩
  | succ n ih =>
    obtain ⟨u,hu,umod⟩ := ih
    obtain ⟨w,hw⟩ := power_linear_remainder (scale n*u) 30
    refine ⟨u+30*(20*30^n*u^2*w),?_,?_⟩
    · rw [period_succ,pow_mul,hu,hw,scale_succ]
      unfold scale
      ring
    · have hz : 30*(20*30^n*u^2*w) ≡ 0 [MOD 30] := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
      simpa only [add_zero] using umod.add hz

/-- Compute the next base-30 digit without forming the full power of 61. -/
@[expose] def localLiftDigit (n e : ℕ) : ℕ :=
  let M := 18000*30^n
  ((719*Mathlib.Tactic.Primality.powMod 61 e (M*30)+121)%(M*30))/M

/-- At input n this exponent attains precision 30^(n+2). -/
@[expose] def localLiftExponent : ℕ → ℕ
  | 0 => 134
  | n+1 => let e := localLiftExponent n; e+(300*30^n)*localLiftDigit n e

private theorem localLiftDigit_eq {n e b : ℕ} (h : 719*61^e+121=scale n*b) : localLiftDigit n e=b%30 := by
  have hm : 0<scale n := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  let M := scale n
  have hc : 719*(61^e%(M*30))+121 ≡ 719*61^e+121 [MOD M*30] :=
    ((Nat.ModEq.refl 719).mul (Nat.mod_modEq _ _)).add (Nat.ModEq.refl 121)
  change ((719*Mathlib.Tactic.Primality.powMod 61 e (M*30)+121)%(M*30))/M=b%30
  rw [Mathlib.Tactic.Primality.powMod_def,show (719*(61^e%(M*30))+121)%(M*30)=(719*61^e+121)%(M*30) from hc,h]
  change ((M*b)%(M*30))/M=b%30
  rw [Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ hm]

private theorem numerator_lift (n : ℕ) :
    ∃ e : ℕ, 0<e ∧ Even e ∧ scale n ∣ 719*61^e+121 ∧ e=localLiftExponent n ∧ e<period n := by
  induction n with
  | zero => exact ⟨134,by decide,by decide,by decide +kernel,rfl,by decide⟩
  | succ n ih =>
    obtain ⟨e,he,even,⟨b,root⟩,defe,below⟩ := ih
    obtain ⟨u,hu,hmod⟩ := period_digit n
    let j := b%30
    obtain ⟨w,hw⟩ := power_linear_remainder (scale n*u) j
    have step : 719*61^(e+period n*j)+121 =
        scale n*(b+719*61^e*u*j+scale n*(719*61^e*u^2*w)) := calc
      _ = (719*61^e+121)+719*61^e*(j*(scale n*u)+(scale n*u)^2*w) := by
        rw [pow_add,pow_mul,hu,hw]
        ring
      _ = _ := by rw [root]; ring
    have coeff : 719*61^e*u≡29 [MOD 30] := by
      simpa only [one_pow,mul_one] using
        (((show 719 ≡ 29 [MOD 30] by decide).mul ((show 61 ≡ 1 [MOD 30] by decide).pow e)).mul hmod)
    have zeroDigit : 30∣b+719*61^e*u*j := by
      have hl : b+719*61^e*u*j ≡ b+29*b [MOD 30] :=
        (Nat.ModEq.refl b).add (coeff.mul (Nat.mod_modEq b 30))
      rw [show b+29*b=30*b by ring] at hl
      exact Nat.dvd_of_mod_eq_zero (Eq.trans hl (Nat.mod_eq_zero_of_dvd (dvd_mul_right 30 b)))
    have hscale : 30∣scale n := dvd_mul_of_dvd_left (by decide : 30∣18000) (30^n)
    have div := dvd_add zeroDigit (dvd_mul_of_dvd_left hscale (719*61^e*u^2*w))
    have periodEven : Even (period n) := ⟨150*30^n,by unfold period; ring⟩
    refine ⟨e+period n*j,Nat.add_pos_left he _,even.add (periodEven.mul_right j),?_,?_,?_⟩
    · rw [scale_succ,step]
      exact Nat.mul_dvd_mul_left (scale n) div
    · simp only [localLiftExponent,←defe,localLiftDigit_eq root,j,period]
    · have hj : j≤29 := by dsimp [j]; omega
      have hh := Nat.mul_le_mul_left (period n) hj
      rw [period_succ]
      omega

/-- The computed exponent is positive, even, below its period, and gives
a positive defect divisible by the requested power. -/
theorem local_lift_exponent_spec (n : ℕ) :
    let e := localLiftExponent n
    0<e ∧ Even e ∧ e<300*30^n ∧ 3*sigma 1 (3^4*61^e)<5*(3^4*61^e) ∧
      30^(n+2)∣5*(3^4*61^e)-3*sigma 1 (3^4*61^e) := by
  obtain ⟨e,pos,even,div,defe,lt⟩ := numerator_lift n
  dsimp only
  rw [←defe]
  have eqM : scale n=20*30^(n+2) := by unfold scale; rw [pow_add]; ring
  rw [eqM,←(local_lift_defect e).2] at div
  exact ⟨pos,even,lt,(local_lift_defect e).1,Nat.dvd_of_mul_dvd_mul_left (by decide : 0<20) div⟩

/-- Every power of 30 divides the strictly positive five-thirds defect at some
positive even exponent. -/
theorem five_thirds_local_lift (k : ℕ) :
    ∃ e : ℕ, 0<e ∧ Even e ∧ 3*sigma 1 (3^4*61^e)<5*(3^4*61^e) ∧
      30^k∣5*(3^4*61^e)-3*sigma 1 (3^4*61^e) := by
  obtain ⟨e,hpos,he,hd,_,_⟩ := numerator_lift k
  have scaleDiv : 20*30^k ∣ scale k := ⟨900,by unfold scale; ring⟩
  have eq := (local_lift_defect e).2
  have div := scaleDiv.trans hd
  rw [←eq] at div
  exact ⟨e,hpos,he,(local_lift_defect e).1,Nat.dvd_of_mul_dvd_mul_left (by decide : 0<20) div⟩

/-- The constructed examples are odd squares with exactly the stated two prime
bases, and still fail the integer equation strictly. -/
theorem two_prime_square_local_nonwitness (k : ℕ) :
    ∃ d : ℕ, Odd d ∧ IsSquare d ∧ d.primeFactors={3,61} ∧
      3*sigma 1 d<5*d ∧ 30^k∣5*d-3*sigma 1 d := by
  obtain ⟨e,hpos,he,lt,div⟩ := five_thirds_local_lift k
  refine ⟨3^4*61^e,(by decide : Odd (3^4:ℕ)).mul ((by decide : Odd (61:ℕ)).pow),?_,?_,lt,div⟩
  · obtain ⟨v,hv⟩ := he
    exact ⟨9*61^v,by rw [hv,pow_add]; ring⟩
  · rw [Nat.primeFactors_mul (by decide) (pow_ne_zero _ (by decide)),
      Nat.primeFactors_prime_pow (by decide : 4≠0) Nat.prime_three,
      Nat.primeFactors_prime_pow hpos.ne' (by decide : Nat.Prime 61)]
    decide

/-- Direct evaluations at precisions 30², 30⁴ and 30⁸. -/
theorem localLiftExponent_controls :
    localLiftExponent 0=134 ∧ localLiftExponent 2=121634 ∧ localLiftExponent 6=162472351634 := by
  decide +kernel

end OddPerfect.FiveThirds
