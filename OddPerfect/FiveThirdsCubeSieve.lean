module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Local tests for the Eisenstein cube coefficient

BRANCH_MAP: A1. Closure: none of the norm-13 multipliers can give the
coefficient −1 of x−ω from a cube of norm divisible by 61.
-/

public section
namespace OddPerfect.FiveThirds

private def cubeCoeff {R : Type*} [CommRing R] (a b u v : R) : R :=
  v*(a^3 - 3*a*b^2 + b^3) + (u-v)*(3*a*b*(a-b))

private theorem test_two : ∀ a b u : ZMod 2, cubeCoeff a b u 0 ≠ -1 := by decide +kernel
private theorem test_three : ∀ a b u : ZMod 3, cubeCoeff a b u 0 ≠ -1 := by decide +kernel

/-- The four multipliers left by the tests at two and three fail modulo 61. -/
private theorem test_sixty_one : ∀ a b : ZMod 61, a^2-a*b+b^2 = 0 →
    cubeCoeff a b 4 1 ≠ -1 ∧ cubeCoeff a b (-3) 1 ≠ -1 ∧
    cubeCoeff a b 3 (-1) ≠ -1 ∧ cubeCoeff a b (-4) (-1) ≠ -1 := by decide +kernel

theorem no_eisenstein_cube_coordinates {a b u v : ℤ} (hn : u^2-u*v+v^2=13)
    (hd : (61:ℤ) ∣ a^2-a*b+b^2) :
    v*(a^3-3*a*b^2+b^3)+(u-v)*(3*a*b*(a-b)) ≠ -1 := by
  intro he
  have localEq (m : ℕ) :
      cubeCoeff (a : ZMod m) (b : ZMod m) (u : ZMod m) (v : ZMod m) = -1 := by
    unfold cubeCoeff
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one] using
        congrArg (fun z : ℤ => (z : ZMod m)) he
  have hv2 : ¬(2:ℤ) ∣ v := by
    intro H
    have eq := localEq 2
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mpr H] at eq
    exact test_two _ _ _ eq
  have hv3 : ¬(3:ℤ) ∣ v := by
    intro H
    have eq := localEq 3
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mpr H] at eq
    exact test_three _ _ _ eq
  have hbound : v^2 ≤ 17 := by nlinarith [sq_nonneg (2*u-v)]
  have hvlt : -4 ≤ v ∧ v ≤ 4 := by
    constructor
    · by_contra! H; nlinarith [mul_nonneg (by omega : 0 ≤ -v-5) (by omega : 0 ≤ -v+5)]
    · by_contra! H; nlinarith [mul_nonneg (by omega : 0 ≤ v-5) (by omega : 0 ≤ v+5)]
  have hcases : (u=4 ∧ v=1) ∨ (u= -3 ∧ v=1) ∨ (u=3 ∧ v= -1) ∨ (u= -4 ∧ v= -1) := by
    have hv : v=1 ∨ v= -1 := by omega
    rcases hv with rfl | rfl
    · have H : (u-4)*(u+3)=0 := by nlinarith
      rcases mul_eq_zero.mp H with h | h <;> omega
    · have H : (u+4)*(u-3)=0 := by nlinarith
      rcases mul_eq_zero.mp H with h | h <;> omega
  have hn61 : (a : ZMod 61)^2 - a*b + b^2 = 0 := by
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 61).mpr hd
  obtain ⟨h1,h2,h3,h4⟩ := test_sixty_one _ _ hn61
  have he61 := localEq 61
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h1 he61
  · exact h2 he61
  · exact h3 he61
  · exact h4 he61

end OddPerfect.FiveThirds
