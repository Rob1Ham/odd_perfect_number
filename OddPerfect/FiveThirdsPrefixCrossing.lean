module

public import OddPerfect.AbundancyLimit
public import OddPerfect.SpoofAbundancy
import Mathlib.Tactic.Positivity

/-!
# Exact integer crossings for the 29, 251, 5231 prefix

BRANCH_MAP: ROOT (five-thirds).

Closure: When the two largest free bases are at least 10²⁴, adjacent integer
values of the next free base cross opposite strict bounds on its abundancy.
The certificate covers the entire fourth-base interval in residue five modulo six.
-/

public section

namespace OddPerfect.FiveThirds

open Finset

private abbrev A : ℕ := 301795217999821000000
private abbrev B : ℕ := 301795165901386651409
private abbrev K : ℕ := 10^24
private abbrev D : ℕ := 10^25

/-- Integer part of the crossing obtained from the two limiting abundancies. -/
@[expose] def prefixCrossing (u : ℕ) : ℕ :=
  (301795217999821000000 * (u-1)) /
  (301795217999821000000 * (u-1) - 301795165901386651409 * u)

private abbrev geom4 (n : ℕ) : ℕ := ∑ i ∈ range 5, n^i

private def crossingCheck (u : ℕ) : Bool :=
  let w := prefixCrossing u
  decide (1 < w ∧
    (A*D+B)*(u^4*w^4) < geom4 u * geom4 w * (B*D) ∧
    u*(w+1)*K^2*B < A*((u-1)*w*(K-1)^2))

set_option maxRecDepth 20000 in
private theorem crossingCertificate :
    (List.range 2019).all (fun i => crossingCheck (5794133 + 6*i)) = true := by
  decide +kernel

/-- Throughout the interval, the degree-four component at the cut lies above
the lower threshold, and the limiting component one integer later lies below
the upper threshold even after allowing two further bases at 10²⁴. -/
theorem prefixCrossing_bounds {u : ℕ} (hlo : 5794131 ≤ u) (hhi : u ≤ 5806242)
    (hmod : u % 6 = 5) :
    1 < prefixCrossing u ∧
    (301795217999821000000/301795165901386651409 : ℚ) + 1/10^25 <
      componentAbundancy u 4 * componentAbundancy (prefixCrossing u) 4 ∧
    primeAbundancyLimit u * primeAbundancyLimit (prefixCrossing u+1) *
      primeAbundancyLimit (10^24)^2 < (301795217999821000000/301795165901386651409 : ℚ) := by
  let w := prefixCrossing u
  have hpos : 0 < u := by omega
  have hu : 5794133 + 6*((u-5794133)/6) = u := by omega
  have hc := List.all_eq_true.mp crossingCertificate ((u-5794133)/6)
    (List.mem_range.mpr (by omega))
  rw [hu] at hc
  obtain ⟨hw,hl,hh⟩ := of_decide_eq_true hc
  change 1 < w at hw
  change (A*D+B)*(u^4*w^4) < geom4 u * geom4 w * (B*D) at hl
  change u*(w+1)*K^2*B < A*((u-1)*w*(K-1)^2) at hh
  change 1 < w ∧ _ < componentAbundancy u 4 * componentAbundancy w 4 ∧
    primeAbundancyLimit u * primeAbundancyLimit (w+1) * primeAbundancyLimit K^2 < _
  refine ⟨hw, ?_, ?_⟩
  · rw [componentAbundancy_eq hpos, componentAbundancy_eq (show 0 < w by omega)]
    rw [div_mul_div_comm]
    have hrat : (301795217999821000000/301795165901386651409 : ℚ) + 1/10^25 =
        ((A*D+B : ℕ) : ℚ) / ((B*D : ℕ) : ℚ) := by norm_num [A,B,D]
    rw [hrat, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hl
  · simp only [primeAbundancyLimit, Nat.add_sub_cancel, div_pow]
    rw [div_mul_div_comm, div_mul_div_comm]
    have hu1 : 0 < u-1 := by omega
    have hw0 : 0 < w := by omega
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hh

end OddPerfect.FiveThirds
