module

public import OddPerfect.FiveThirdsRecurringPrefix
public import OddPerfect.FiveThirdsGap
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp

/-!
# Exact index bounds for the recurring nine-prime support

BRANCH_MAP: ROOT (five-thirds).
Closure: The fixed exponent floors turn the divisor-sum equality into two
rational bounds on x,y. An integer outside both bounds rules out its row.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

local notation "H" => primeAbundancyLimit
private abbrev target : ℚ := 2950753/2815321
private abbrev fixedLimit := H 131 * H 21491 * H 29 * H 251 * H 5231
private abbrev fixedLower := componentAbundancy 131 30 * componentAbundancy 21491 28 *
  componentAbundancy 29 46 * componentAbundancy 251 28 * componentAbundancy 5231 18

/-- The fixed components have relative index at least 1−10⁻⁶⁴.
The actual comparison is an exact rational inequality. -/
private theorem fixed_lower_ratio : fixedLimit * (1-(1:ℚ)/10^64) ≤ fixedLower := by decide +kernel

/-- Ratio still required from the top components after dividing by the six limiting indices. -/
@[expose] def gapRatio (u : ℕ) : ℚ := (301795217999821000000/301795165901386651409 : ℚ) /
  primeAbundancyLimit u

/-- Relative contribution guaranteed by the six known bases at the indicated exponent of u. -/
@[expose] def gapCorrection (u e : ℕ) : ℚ := (1-(1:ℚ)/10^64) * (1-1/(u:ℚ)^(e+1))

private theorem limit_pos {b : ℕ} (hb : 1 < b) : 0 < H b := by
  unfold primeAbundancyLimit
  exact div_pos (by exact_mod_cast (by omega : 0 < b)) (by exact_mod_cast (by omega : 0 < b-1))

/-- A lower bound for x, rounded up to its class 5 modulo 6. -/
@[expose] def gapXMin (u : ℕ) : ℕ :=
  let m := max 5000000000 (prefixCrossing u + 1)
  m + (11 - m%6)%6

/-- Uniform upper bound for the top component's index. -/
@[expose] def gapTopLimit : ℚ := primeAbundancyLimit (10^85)

/-- Integer bound on y obtained by solving the upper index inequality at the least x. -/
@[expose] def gapYMax (u : ℕ) : ℕ :=
  let K := gapRatio u
  let Q := H (gapXMin u) * gapTopLimit
  if Q < K then min (10^24) ⌈K/(K-Q)⌉₊ else 10^24

private theorem grid_lower {u x : ℕ} (hx : 5000000000 ≤ x) (hw : prefixCrossing u < x)
    (h6 : x%6=5) : gapXMin u ≤ x := by
  simp only [gapXMin]; omega

/-- Both index inequalities follow from the exact support and the indicated floors.
The lower inequality retains the finite index of x, which can also be held exact. -/
theorem gap_index_bounds {t u x y p eu ex : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5794131 ≤ u) (hux : u<x) (hxy : x<y) (hyp : y<p) (hp : 10^85 ≤ p)
    (h131 : 30 ≤ t.factorization 131) (h21491 : 28 ≤ t.factorization 21491)
    (h29 : 46 ≤ t.factorization 29) (h251 : 28 ≤ t.factorization 251)
    (h5231 : 18 ≤ t.factorization 5231) (hfu : eu ≤ t.factorization u)
    (hfx : ex ≤ t.factorization x) (hfy : 4 ≤ t.factorization y) :
    gapCorrection u eu * H x * H y * (1-1/(x:ℚ)^(ex+1)) * (1-1/(y:ℚ)^5) ≤ gapRatio u ∧
    gapRatio u ≤ H x * H y * gapTopLimit := by
  let f := fun b => componentAbundancy b (t.factorization b)
  have idx := prefix_index_product ht h hsupp (by omega) (by omega) hux (by omega) hxy hyp
  change f 131 * (f 21491 * (f 29 * (f 251 * (f 5231 * (f u * (f x * (f y * f p))))))) = target at idx
  have lower {b E : ℕ} (hb : 0 < b) (hE : E ≤ t.factorization b) :
      1 ≤ componentAbundancy b E ∧ componentAbundancy b E ≤ f b :=
    ⟨one_le_componentAbundancy _ _,prefix_index_lower hb (le_refl _) hE⟩
  have upper {b B : ℕ} (hB : 1 < B) (hle : B ≤ b) : 1 ≤ f b ∧ f b ≤ H B :=
    ⟨one_le_componentAbundancy _ _,prefix_index_upper hB hle⟩
  have ll := prefix_product_bound (lower (by decide) h131) (prefix_product_bound (lower (by decide) h21491)
    (prefix_product_bound (lower (by decide) h29) (prefix_product_bound (lower (by decide) h251)
    (prefix_product_bound (lower (by decide) h5231) (prefix_product_bound (lower (by omega) hfu)
    (prefix_product_bound (lower (by omega) hfx) (prefix_product_bound (lower (by omega) hfy)
      ⟨le_refl 1,one_le_componentAbundancy p (t.factorization p)⟩)))))))
  have uu := prefix_product_bound (upper (by decide) (le_refl 131)) (prefix_product_bound (upper (by decide) (le_refl 21491))
    (prefix_product_bound (upper (by decide) (le_refl 29)) (prefix_product_bound (upper (by decide) (le_refl 251))
    (prefix_product_bound (upper (by decide) (le_refl 5231)) (prefix_product_bound (upper (by omega) (le_refl u))
    (prefix_product_bound (upper (by omega) (le_refl x)) (prefix_product_bound (upper (by omega) (le_refl y))
      (upper (by decide) hp))))))))
  have fixedEq : fixedLimit * (301795217999821000000/301795165901386651409 : ℚ) = target := by decide +kernel
  have scale : 0 < fixedLimit * H u := mul_pos (by decide +kernel) (limit_pos (by omega))
  have eqRatio : fixedLimit * H u * gapRatio u = target := by
    unfold gapRatio
    rw [mul_assoc,mul_div_cancel₀ _ (limit_pos (by omega : 1<u)).ne']; exact fixedEq
  constructor
  · apply (mul_le_mul_iff_right₀ scale).mp
    rw [eqRatio]
    have nn (b E : ℕ) : 0 ≤ componentAbundancy b E := zero_le_one.trans (one_le_componentAbundancy b E)
    have hscl := mul_le_mul_of_nonneg_right fixed_lower_ratio (mul_nonneg (mul_nonneg (nn u eu) (nn x ex)) (nn y 4))
    have low : fixedLower * (componentAbundancy u eu * componentAbundancy x ex * componentAbundancy y 4) ≤ target := by
      simpa only [fixedLower,mul_assoc,mul_one] using ll.2.trans_eq idx
    have lo := hscl.trans low
    rw [prefix_component_correction (by omega : 1<u), prefix_component_correction (by omega : 1<x), prefix_component_correction (by omega : 1<y)] at lo
    simpa only [gapCorrection, mul_assoc,mul_left_comm,mul_comm] using lo
  · apply (mul_le_mul_iff_right₀ scale).mp
    rw [eqRatio]
    simpa only [fixedLimit,gapTopLimit,mul_assoc] using idx.symm.trans_le uu.2

/-- The exact index at x can be retained on the upper side when its exponent is four. -/
theorem gap_quartic_upper {t u x y p : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5794131 ≤ u) (hux : u<x) (hxy : x<y) (hyp : y<p) (hp : 10^85 ≤ p)
    (he : t.factorization x=4) :
    gapRatio u ≤ componentAbundancy x 4 * H y * gapTopLimit := by
  let f := fun b => componentAbundancy b (t.factorization b)
  have idx := prefix_index_product ht h hsupp (by omega) (by omega) hux (by omega) hxy hyp
  change f 131 * (f 21491 * (f 29 * (f 251 * (f 5231 * (f u * (f x * (f y * f p))))))) = target at idx
  have upper {b B : ℕ} (hB : 1 < B) (hle : B ≤ b) : 1 ≤ f b ∧ f b ≤ H B :=
    ⟨one_le_componentAbundancy _ _,prefix_index_upper hB hle⟩
  have uu := prefix_product_bound (upper (by decide) (le_refl 131)) (prefix_product_bound (upper (by decide) (le_refl 21491))
    (prefix_product_bound (upper (by decide) (le_refl 29)) (prefix_product_bound (upper (by decide) (le_refl 251))
    (prefix_product_bound (upper (by decide) (le_refl 5231)) (prefix_product_bound (upper (by omega) (le_refl u))
    (prefix_product_bound (show 1 ≤ f x ∧ f x ≤ componentAbundancy x 4 from ⟨one_le_componentAbundancy _ _,by simp [f,he]⟩) (prefix_product_bound (upper (by omega) (le_refl y))
      (upper (by decide) hp))))))))
  have fixedEq : fixedLimit * (301795217999821000000/301795165901386651409 : ℚ) = target := by decide +kernel
  have scale : 0 < fixedLimit * H u := mul_pos (by decide +kernel) (limit_pos (by omega))
  have eqRatio : fixedLimit * H u * gapRatio u = target := by
    unfold gapRatio
    rw [mul_assoc,mul_div_cancel₀ _ (limit_pos (by omega : 1<u)).ne']; exact fixedEq
  apply (mul_le_mul_iff_right₀ scale).mp
  rw [eqRatio]
  simpa only [fixedLimit,gapTopLimit,mul_assoc] using idx.symm.trans_le uu.2

/-- Inverting the upper index inequality turns the lower bound at x into a ceiling at y. -/
theorem gap_box {u x y : ℕ} (hx : 5000000000 ≤ x) (hw : prefixCrossing u < x) (h6 : x%6=5)
    (hxy : x<y) (hy : y<10^24) (hh : gapRatio u ≤ H x * H y * gapTopLimit) :
    gapXMin u ≤ x ∧ y ≤ gapYMax u := by
  have hmin : 1 < gapXMin u := by simp only [gapXMin]; omega
  have hl := grid_lower hx hw h6
  have hbound := primeAbundancyLimit_antitone hmin hl
  have hY : 0 ≤ H y := (limit_pos (by omega)).le
  have hJ : 0 ≤ gapTopLimit := (limit_pos (by decide : 1 < 10^85)).le
  have hle := hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hY) hJ)
  refine ⟨hl,?_⟩
  unfold gapYMax; dsimp only; split
  case isFalse => omega
  case isTrue hlt =>
    refine le_min (by omega) ?_
    let Q := H (gapXMin u) * gapTopLimit
    change Q < gapRatio u at hlt
    have hin : gapRatio u ≤ Q * H y := by simpa only [Q,mul_assoc,mul_comm,mul_left_comm] using hle
    have hpos : (0 : ℚ) < (y:ℚ)-1 := by
      have : (1:ℚ)<y := by exact_mod_cast (by omega : 1<y)
      linarith
    rw [primeAbundancyLimit, Nat.cast_sub (by omega : 1 ≤ y), Nat.cast_one, ← mul_div_assoc] at hin
    have h' := (le_div_iff₀ hpos).mp hin
    have hyq : (y:ℚ) ≤ gapRatio u / (gapRatio u-Q) :=
      (le_div_iff₀ (sub_pos.mpr hlt)).mpr (by linarith)
    exact_mod_cast hyq.trans (Nat.le_ceil _)

end OddPerfect.FiveThirds
