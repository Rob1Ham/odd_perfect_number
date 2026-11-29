module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The thirty-fifth cyclotomic value between consecutive scaled squares

BRANCH_MAP: ROOT (five-thirds subcase).

Closure: When every prime in the Φ₃₅ block is two modulo three and has order
35, its nonsquareness and residue one modulo three force two distinct targets
in the length-175 branch.
-/

public section

namespace OddPerfect.FiveThirds

open Polynomial

private def phi35Value {R : Type*} [CommRing R] (x : R) : R :=
  x^24 - x^23 + x^19 - x^18 + x^17 - x^16 + x^14 - x^13 + x^12 -
    x^11 + x^10 - x^8 + x^7 - x^6 + x^5 - x + 1

private theorem phi35_polynomial : cyclotomic 35 ℤ = phi35Value X := by
  have h := prod_cyclotomic_eq_X_pow_sub_one (n := 35) (by decide) ℤ
  rw [show Nat.divisors 35 = {1, 5, 7, 35} by decide] at h
  simp only [Finset.prod_insert (show 1 ∉ ({5, 7, 35} : Finset ℕ) by decide),
    Finset.prod_insert (show 5 ∉ ({7, 35} : Finset ℕ) by decide),
    Finset.prod_insert (show 7 ∉ ({35} : Finset ℕ) by decide),
    Finset.prod_singleton, ← mul_assoc] at h
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (cyclotomic_ne_zero 1 ℤ)
    (cyclotomic_ne_zero 5 ℤ)) (cyclotomic_ne_zero 7 ℤ))
  rw [h, cyclotomic_one]
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [cyclotomic_prime ℤ 5, cyclotomic_prime ℤ 7]
  simp [Finset.sum_range_succ, phi35Value]
  ring

private theorem phi35_eval (x : ℤ) : (cyclotomic 35 ℤ).eval x = phi35Value x := by
  rw [phi35_polynomial]
  simp [phi35Value]

/-- The polynomial part of 2²² times the formal square root at infinity. -/
private def scaledRoot (x : ℤ) : ℤ :=
  4194304*x^12 - 2097152*x^11 - 524288*x^10 - 262144*x^9 - 163840*x^8 +
    1982464*x^7 - 1134592*x^6 + 1767424*x^5 - 1234560*x^4 - 389824*x^3 +
    1345552*x^2 - 944952*x + 731439

/- After shifting the base by one million, the scaled root and both square
gaps have strictly positive constant terms and nonnegative coefficients. -/
set_option maxHeartbeats 4000000 in
private theorem phi35_gaps (t : ℤ) (ht : 0 ≤ t) :
    0 < scaledRoot (t + 1000000) ∧
    (scaledRoot (t + 1000000) - 1)^2 < 4194304^2 * phi35Value (t + 1000000) ∧
    4194304^2 * phi35Value (t + 1000000) < (scaledRoot (t + 1000000))^2 := by
  refine ⟨?_, sub_pos.mp ?_, sub_pos.mp ?_⟩ <;> dsimp [scaledRoot, phi35Value] <;>
    ring_nf <;> positivity

/-- Every Φ₃₅ value at an integer base at least one million is a nonsquare. -/
theorem phi35_not_isSquare {p : ℕ} (hp : 1000000 ≤ p) :
    ¬ IsSquare ((cyclotomic 35 ℤ).eval (p : ℤ)) := by
  have hp' : (1000000 : ℤ) ≤ p := by exact_mod_cast hp
  rcases phi35_gaps ((p : ℤ) - 1000000) (by omega) with ⟨hq, hlo, hhi⟩
  simp only [sub_add_cancel] at hq hlo hhi
  rintro ⟨a, ha⟩
  rw [phi35_eval] at ha
  have hs : 4194304^2 * phi35Value (p : ℤ) = |4194304 * a|^2 := by
    rw [ha, sq_abs]
    ring
  rw [hs] at hlo hhi
  have h1 := (sq_lt_sq₀ (abs_nonneg _) hq.le).mp hhi
  have h2 := (sq_lt_sq₀ (show 0 ≤ scaledRoot (p : ℤ) - 1 by omega) (abs_nonneg _)).mp hlo
  omega

private theorem phi35_eval_pos {p : ℕ} (hp : 1000000 ≤ p) :
    0 < (cyclotomic 35 ℤ).eval (p : ℤ) := by
  have hp' : (1000000 : ℤ) ≤ p := by exact_mod_cast hp
  have hlo := (phi35_gaps ((p : ℤ) - 1000000) (by omega)).2.1
  simp only [sub_add_cancel] at hlo
  rw [phi35_eval]
  nlinarith only [hlo, sq_nonneg (scaledRoot (p : ℤ) - 1)]

/-- The natural absolute value of Φ₃₅ is also a nonsquare at these bases. -/
theorem phi35_natAbs_not_isSquare {p : ℕ} (hp : 1000000 ≤ p) :
    ¬ IsSquare ((cyclotomic 35 ℤ).eval (p : ℤ)).natAbs := by
  rintro ⟨a, ha⟩
  apply phi35_not_isSquare hp
  refine ⟨(a : ℤ), ?_⟩
  have h := congrArg (fun n : ℕ => (n : ℤ)) ha
  simpa only [Int.natCast_natAbs, abs_of_pos (phi35_eval_pos hp), Nat.cast_mul] using h

/-- At bases congruent to two modulo three, the positive Φ₃₅ block is one modulo three. -/
theorem phi35_natAbs_mod_three {p : ℕ} (hp : 1000000 ≤ p) (hmod : p % 3 = 2) :
    ((cyclotomic 35 ℤ).eval (p : ℤ)).natAbs % 3 = 1 := by
  have hbase : (3 : ℤ) ∣ (p : ℤ) - (-1) := by omega
  have hd := hbase.trans (Polynomial.sub_dvd_eval_sub (p : ℤ) (-1) (cyclotomic 35 ℤ))
  have hunit : (cyclotomic 35 ℤ).eval (-1) = 1 := by
    rw [phi35_eval]
    norm_num [phi35Value]
  rw [hunit] at hd
  have habs := Int.natCast_natAbs ((cyclotomic 35 ℤ).eval (p : ℤ))
  rw [abs_of_pos (phi35_eval_pos hp)] at habs
  omega

end OddPerfect.FiveThirds
