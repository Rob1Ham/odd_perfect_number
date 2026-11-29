module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Even exponent gaps in Ochem–Zelinsky Question 10

BRANCH_MAP: RELATED.
Closure: compare the exact square factors to exclude an infinite range of
even exponent gaps without any bound on the output primes.

The integer h and the inequality G(y) h ≤ P follow the calculation in the
project's research/RH_GRH_CLOSEOUT.md, section on even gaps.
-/
public section
namespace OddPerfect.QuestionTen

/-- A square quotient gives a positive complementary factor h and a bound
on the smaller quadratic value, uniformly in the two inputs. -/
theorem square_quotient_factors {x y P : ℤ} (hy : 1≤y) (hP : 7≤P)
    (hx : 0≤x) (he : x^2+x+1=P^2*(y^2+y+1)) :
    ∃ D h : ℤ, 0<D ∧ 0<h ∧ h<P ∧ D=(2*x+1)-P*(2*y+1) ∧
      D^2+3=P*h ∧ h=3*P-2*D*(2*y+1) ∧ (y^2+y+1)*h≤P := by
  let X := 2*x+1
  let Y := 2*y+1
  let G := y^2+y+1
  have x0 : 0≤X := by dsimp [X]; omega
  have y2 : 3≤Y := by dsimp [Y]; omega
  have p0 : 0≤P := by omega
  have yy : Y^2+3=4*G := by dsimp [Y,G]; ring
  have eqn : X^2+3=(P*Y)^2+3*P^2 := by dsimp [X,Y]; nlinarith only [he]
  have py0 : 0≤P*Y := mul_nonneg p0 (by omega)
  have pyx : P*Y<X := by
    by_contra! hn
    have hh := mul_self_le_mul_self x0 hn
    nlinarith only [hh,eqn,mul_nonneg (show 0≤P-7 by omega) (show 0≤P+7 by omega)]
  let D := X-P*Y
  let h := 3*P-2*D*Y
  have d0 : 0<D := sub_pos.mpr pyx
  have eD : D^2+3=P*h := by dsimp [D,h]; nlinarith only [eqn]
  have h0 : 0<h := by
    by_contra! hn
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos p0 hn,eD,sq_nonneg D]
  have hP' : h<P := by
    by_contra! hn
    have pp := mul_le_mul_of_nonneg_left hn p0
    have pd : P≤D := by
      by_contra! hd
      have ds := mul_self_le_mul_self d0.le (show D≤P-1 by omega)
      nlinarith only [ds,pp,eD,hP]
    have dy := mul_le_mul_of_nonneg_left y2 d0.le
    dsimp [h] at hn
    nlinarith only [hn,dy,pd,hP]
  have dY : 2*D*Y=3*P-h := by dsimp [h]; ring
  have id : 16*G*(P*h-3)=(3*P+h)^2-36 := by
    calc
      16*G*(P*h-3) = (2*D*Y)^2+12*(P*h-3) := by
        rw [← eD]; nlinarith only [congrArg (fun z : ℤ => z*D^2) yy]
      _ = _ := by rw [dY]; ring
  have hh : P-1≤h*(P-h) := by
    nlinarith only [mul_nonneg (show 0≤h-1 by omega) (show 0≤P-h-1 by omega)]
  have prod := mul_le_mul hh (show 7*P+1≤7*P+h by omega)
    (show 0≤7*P+1 by omega) (show 0≤h*(P-h) by omega)
  have diff : h*((3*P+h)^2-36)≤16*P*(P*h-3) := by
    nlinarith only [prod,mul_nonneg (show 0≤P-7 by omega) (show 0≤7*P-5 by omega),h0]
  have bound : G*h≤P := by
    by_contra! hn
    have pos : 0<P*h-3 := by nlinarith only [eD,mul_pos d0 d0]
    have strict := mul_pos (sub_pos.mpr hn) pos
    nlinarith only [strict,diff,congrArg (fun z : ℤ => h*z) id]
  exact ⟨D,h,d0,h0,hP',rfl,eD,rfl,bound⟩

end OddPerfect.QuestionTen
