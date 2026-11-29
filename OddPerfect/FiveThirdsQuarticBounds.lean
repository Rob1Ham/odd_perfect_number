module

public import OddPerfect.FiveThirdsGapRows
import Mathlib.Tactic.FieldSimp

/-!
# Index bounds at exponent four

BRANCH_MAP: ROOT (five-thirds).
Closure: At exponent four the finite component at x gives a rational band for
y. A certificate excluding a cofactor throughout this band closes its row.
-/

public section

namespace OddPerfect.FiveThirds

open Finset

local notation "H" => primeAbundancyLimit

@[expose] def quarticLowerRatio (u eu : ℕ) : ℚ :=
  gapCorrection u eu * (1-1/(gapXMin u:ℚ)^5) / gapRatio u

@[expose] def quarticUpperRatio (u : ℕ) : ℚ := gapTopLimit / gapRatio u

/-- Recover a nonnegative rational exactly from its natural numerator and denominator. -/
theorem quartic_ratio_eq {q : ℚ} (h : 0 ≤ q) : (q.num.toNat : ℚ)/q.den = q := by
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr h),Rat.num_div_den]

private theorem correction_nonneg {a : ℕ} (ha : 1 ≤ a) (e : ℕ) : 0 ≤ 1-1/(a:ℚ)^e := by
  have hq : (1:ℚ) ≤ a := by exact_mod_cast ha
  exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hq) |>.trans_eq (by norm_num))

/-- The exact fourth component of x lies between the same two ratios for its entire row. -/
theorem quartic_index_band {t u x y p eu : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u<x) (hxy : x<y) (hyp : y<p)
    (hx : 5000000000 ≤ x) (hx' : x<25000000000) (hfu : eu ≤ t.factorization u)
    (hex : t.factorization x=4) :
    0 ≤ quarticLowerRatio u eu ∧ 0 ≤ quarticUpperRatio u ∧
    quarticLowerRatio u eu * componentAbundancy x 4 * H y ≤ 1 ∧
    1 ≤ quarticUpperRatio u * componentAbundancy x 4 * H y := by
  obtain ⟨um,xl,_,hp,bounds⟩ := gap_row_inputs ht hsq h hs hsupp hu huR hux hxy hyp hx hx'
  obtain ⟨umin,_,_,_⟩ := mem_prefixCandidates_iff.mp um
  have lpos : 1 ≤ gapXMin u := by simp only [gapXMin]; omega
  have lp : (0:ℚ)<gapXMin u := by exact_mod_cast (by omega : 0<gapXMin u)
  have hlq : (gapXMin u:ℚ) ≤ y := by exact_mod_cast (xl.trans hxy.le)
  have corr := sub_le_sub_left (one_div_le_one_div_of_le (pow_pos lp 5)
    (pow_le_pow_left₀ lp.le hlq 5)) (1:ℚ)
  have hpos (a : ℕ) (ha : 1<a) : 0 < H a := by
    unfold primeAbundancyLimit
    exact div_pos (by exact_mod_cast (by omega : 0<a)) (by exact_mod_cast (by omega : 0<a-1))
  have Kpos : 0 < gapRatio u := div_pos (by decide +kernel) (hpos u (by omega))
  have gpos : 0 ≤ gapCorrection u eu := mul_nonneg (by decide +kernel) (correction_nonneg (by omega) _)
  have jpos : 0 ≤ gapTopLimit := (hpos (10^85) (by decide)).le
  have gI : 0 ≤ gapCorrection u eu * componentAbundancy x 4 * H y :=
    mul_nonneg (mul_nonneg gpos (zero_le_one.trans (one_le_componentAbundancy x 4))) (hpos y (by omega)).le
  have lo := (bounds eu hfu 4 hex.ge).1
  have lo' : gapCorrection u eu * componentAbundancy x 4 * H y * (1-1/(y:ℚ)^5) ≤ gapRatio u := by
    rw [prefix_component_correction (by omega : 1<x)]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using lo
  have low := (mul_le_mul_of_nonneg_left corr gI).trans lo'
  have hi := gap_quartic_upper ht h hsupp umin hux hxy hyp hp.le hex
  refine ⟨div_nonneg (mul_nonneg gpos (correction_nonneg lpos 5)) Kpos.le,
    div_nonneg jpos Kpos.le,?_,?_⟩
  · unfold quarticLowerRatio
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_one Kpos]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using low
  · unfold quarticUpperRatio
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_le_div Kpos]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hi

end OddPerfect.FiveThirds
