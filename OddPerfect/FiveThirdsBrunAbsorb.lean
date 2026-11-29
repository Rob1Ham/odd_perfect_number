module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error terms at dyadic endpoints of the ordinary prime sieve

BRANCH_MAP: ROOT. Closure argument: Bound the eligible ordinary prime count
by a convergent reciprocal sieve, so every exact-five two-high candidate
intersects a fixed finite set of ordinary bases.
-/

public section
namespace OddPerfect.FiveThirds
open Filter
open scoped Topology

private theorem scale_room {m n : ℕ} (hm : 8≤m) (hn : m^17≤n) :
    m^15+m≤n ∧ (m^15*(2*m))*2+m≤n := by
  have one : 1≤m := by omega
  have grow : m≤m^16 := by simpa using pow_le_pow_right' one (show 1≤16 by decide)
  have base := pow_le_pow_right' one (show 15≤16 by decide)
  have enough : 5*m^16≤m^17 := by
    calc
      _ ≤ m*m^16 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have eq : (m^15*(2*m))*2=4*m^16 := by ring
  rw [eq]
  constructor <;> omega

private theorem dyadic_ratio {a m n : ℕ} (h : a+m≤n) : (2:ℝ)^a/(2:ℝ)^n≤1/(2:ℝ)^m := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

/-- Terms from the small input primes and the interval-count rounding. -/
theorem brun_dyadic_rounding {m n : ℕ} (hm : 8≤m) (hn : m^17≤n) :
    (((2:ℝ)^(m^15))+(((2:ℝ)^(m^15))^(2*m))^2)/(2:ℝ)^n≤2/(2:ℝ)^m := by
  obtain ⟨h₁,h₂⟩ := scale_room hm hn
  rw [add_div,←pow_mul,←pow_mul]
  have left := dyadic_ratio h₁
  have right := dyadic_ratio (show m^15*(2*m*2)+m≤n by simpa only [Nat.mul_assoc] using h₂)
  calc
    _ ≤ _ := add_le_add left right
    _ = _ := by rw [←add_div]; norm_num

/-- Exponentials absorb each fixed polynomial factor occurring in the chosen scales. -/
theorem brun_eventually_pow_le_two_pow (j : ℕ) : ∀ᶠ m : ℕ in atTop, (m:ℝ)^j≤(2:ℝ)^m := by
  have conv := tendsto_pow_const_div_const_pow_of_one_lt j (by norm_num : (1:ℝ)<2)
  filter_upwards [(tendsto_order.mp conv).2 1 (by norm_num)] with m hm
  simpa using (div_lt_iff₀ (by positivity : 0<(2:ℝ)^m)).mp hm |>.le

end OddPerfect.FiveThirds
