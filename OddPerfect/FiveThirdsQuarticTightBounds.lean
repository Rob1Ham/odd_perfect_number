module

public import OddPerfect.FiveThirdsGapRows

/-!
# A tighter quartic box after excluding small values of y

BRANCH_MAP: ROOT (five-thirds).
Closure: A successful gap test up to T forces y above T. Its smaller limiting
abundancy then gives an upper bound for x, narrowing the quartic search.
-/

public section

namespace OddPerfect.FiveThirds

/-- The order x < y and the gap exclusion both give lower bounds for y. -/
@[expose] def quarticYMin (u T : ℕ) : ℕ := max (gapXMin u + 1) (T + 1)

/-- Upper bound on x obtained by inverting the limiting index at the new y floor. -/
@[expose] def quarticTightZ (u T : ℕ) : ℕ :=
  let old := min 24999999999 (gapYMax u)
  let K := gapRatio u
  let Q := primeAbundancyLimit (quarticYMin u T) * gapTopLimit
  if Q<K then min old ⌈K/(K-Q)⌉₊ else old

/-- Every completion in an exponent-four row surviving the gap test up to T
lies in the tighter box. -/
theorem quartic_tight_box {t u x y p T : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u<x) (hxy : x<y) (hyp : y<p)
    (hx : 5000000000 ≤ x) (hx' : x<25000000000) (hfu : 10≤t.factorization u)
    (hex : t.factorization x=4) (check : gapRowCheckUpTo u 10 4 T=true) :
    quarticYMin u T ≤ y ∧ x ≤ quarticTightZ u T := by
  obtain ⟨_,xl,yv,_,bounds⟩ := gap_row_inputs ht hsq h hs hsupp hu huR hux hxy hyp hx hx'
  have hT : T<y := by
    by_contra! hy
    exact gap_row_impossible_up_to ht hsq h hs hsupp hu huR hux hxy hyp hx hx' hex.ge hfu hy check
  have hY : quarticYMin u T ≤ y := max_le (by omega) (by omega)
  have hB : 1<quarticYMin u T := by simp only [quarticYMin,gapXMin]; omega
  have hOld : x ≤ min 24999999999 (gapYMax u) := le_min (by omega) (hxy.le.trans yv)
  refine ⟨hY,?_⟩
  unfold quarticTightZ
  dsimp only
  split
  case isFalse => exact hOld
  case isTrue hQ =>
    refine le_min hOld ?_
    let Q := primeAbundancyLimit (quarticYMin u T)*gapTopLimit
    change Q < gapRatio u at hQ
    have hi := (bounds 10 hfu 4 hex.ge).2
    have hJ : (0:ℚ) ≤ gapTopLimit := by decide +kernel
    have hX : 0 ≤ primeAbundancyLimit x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hyB := primeAbundancyLimit_antitone hB hY
    have hbound := hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyB hX) hJ)
    have hin : gapRatio u ≤ Q*primeAbundancyLimit x := by
      simpa only [Q,mul_assoc,mul_comm,mul_left_comm] using hbound
    have hxq : (1:ℚ)<x := by exact_mod_cast (by omega : 1<x)
    rw [primeAbundancyLimit, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one, ←mul_div_assoc] at hin
    have hcross := (le_div_iff₀ (sub_pos.mpr hxq)).mp hin
    have hz : (x:ℚ) ≤ gapRatio u/(gapRatio u-Q) :=
      (le_div_iff₀ (sub_pos.mpr hQ)).mpr (by linarith)
    exact_mod_cast hz.trans (Nat.le_ceil _)

end OddPerfect.FiveThirds
