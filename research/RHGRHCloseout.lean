import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The two point bounds below are external inputs from the complete tables
for 24.a4 and 360.a2. The conclusions exclude simultaneous outputs among
the exceptional ordinary sources in Ochem and Zelinsky's Lemma 8.
-/
namespace RHGRHCloseout

def curve24Bound : Prop :=
  ∀ u v : ℚ, v^2 = u^3 - u^2 - 4*u + 4 → u ≤ 4

def curve360Bound : Prop :=
  ∀ u v : ℤ, v^2 = u^3 - 63*u + 162 → u ≤ 153

theorem no_three_p_and_three_p_sq (table : curve24Bound) {x y p : ℚ}
    (hp : 1 < p) (hx : x^2+x+1 = 3*p^2) (hy : y^2+y+1 = 3*p) : False := by
  have hsx : (2*x+1)^2 = 3*(4*p^2-1) := by linear_combination 4 * hx
  have hsy : (2*y+1)^2 = 3*(4*p-1) := by linear_combination 4 * hy
  have point : ((2/3 : ℚ)*(2*x+1)*(2*y+1))^2 =
      (4*p)^3 - (4*p)^2 - 4*(4*p) + 4 := by
    calc
      _ = (4/9 : ℚ)*(2*x+1)^2*(2*y+1)^2 := by ring
      _ = _ := by rw [hsx, hsy]; ring
  linarith [table _ _ point]

theorem no_p_and_three_p_sq (table : curve360Bound) {x y p : ℤ}
    (hy5 : 5 ≤ y) (hx : x^2+x+1 = 3*p^2) (hy : y^2+y+1 = p) : False := by
  subst p
  let u := 3*(2*y+1)^2+6
  let v := 6*(2*y+1)*(2*x+1)
  have point : v^2 = u^3 - 63*u + 162 := by
    dsimp [u, v]
    linear_combination 144*(2*y+1)^2 * hx
  have bound := table _ _ point
  dsimp [u] at bound
  nlinarith [sq_nonneg (y-5)]

/-- Here e is the exponent of 3, ordinary primes are counted by o₁, o₂,
and the capacity inequality allows at most one exceptional source. -/
theorem restrained_count {o₁ o₂ e ω : ℕ}
    (capacity : o₁+o₂ ≤ 2*o₁+1) (copies : o₁ ≤ e) (support : ω = 2+o₁+o₂) :
    ω ≤ 2*e+3 := by omega

#print axioms no_three_p_and_three_p_sq
#print axioms no_p_and_three_p_sq
#print axioms restrained_count

end RHGRHCloseout
