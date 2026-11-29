module

public import OddPerfect.FiveThirdsQuarticShape
public import OddPerfect.SpoofAbundancy
public import OddPerfect.AbundancyLimit

/-!
# Certifying a quartic cofactor crossing

BRANCH_MAP: ROOT (five-thirds).
Closure: If a checked cut excludes both halves of the x-grid for each possible
cofactor and y-exponent, the branch with exponent four at x is impossible.
-/

public section

namespace OddPerfect.FiveThirds

open Finset

private theorem roundUp_le {a y : ℕ} (hle : a≤y) (hmod : y%30=11) : roundUpEleven a ≤ y := by
  unfold roundUpEleven
  omega

private theorem le_roundDown {a y : ℕ} (hle : y≤a) (hmod : y%30=11) : y ≤ roundDownEleven a := by
  unfold roundDownEleven
  split <;> omega

private theorem quartic_mono : Monotone prefixQuartic := by
  intro a b h
  unfold prefixQuartic
  gcongr

private theorem quartic_root_unique {x r M : ℕ} (hx : 0<x) (he : prefixQuartic x=M)
    (hr : r^4 ≤ M) (hr' : M < (r+1)^4) : r=x := by
  have lower : x^4 ≤ M := by rw [← he]; unfold prefixQuartic; nlinarith
  have upper : M < (x+1)^4 := by rw [← he]; unfold prefixQuartic; nlinarith [sq_nonneg x]
  rcases lt_trichotomy r x with h | h | h
  · have := Nat.pow_le_pow_left (show r+1 ≤ x from h) 4; omega
  · exact h
  · have := Nat.pow_le_pow_left (show x+1 ≤ r from h) 4; omega

private theorem index_as_fraction {a b x y : ℕ} (hx : 0<x) :
    (a:ℚ)/b * componentAbundancy x 4 * primeAbundancyLimit y =
      ((a*prefixQuartic x*y : ℕ) : ℚ) / ((b*x^4*(y-1) : ℕ) : ℚ) := by
  have he : ∑ i ∈ range (4+1), x^i = prefixQuartic x := by
    simp [sum_range_succ,prefixQuartic]; ring
  rw [componentAbundancy_eq hx,he,primeAbundancyLimit]
  push_cast
  ring

private theorem lower_y {a b x y : ℕ} (hb : 0<b) (hx : 0<x) (hy : 1<y) (hmod : y%30=11)
    (h : (a:ℚ)/b * componentAbundancy x 4 * primeAbundancyLimit y ≤ 1) :
    let N := b*x^4
    let D := N-a*prefixQuartic x
    0 < D ∧ roundUpEleven ((N+D-1)/D) ≤ y := by
  have hprod : 0<b*x^4*(y-1) := Nat.mul_pos (Nat.mul_pos hb (pow_pos hx _)) (by omega)
  rw [index_as_fraction hx,div_le_iff₀ (by exact_mod_cast hprod),one_mul] at h
  have hc : a*prefixQuartic x*y ≤ b*x^4*(y-1) := by exact_mod_cast h
  let N := b*x^4
  let K := a*prefixQuartic x
  have hn : 0<N := by dsimp [N]; positivity
  change K*y ≤ N*(y-1) at hc
  have hsum : N*(y-1)+N=N*y := by rw [← Nat.mul_succ,show (y-1).succ=y by omega]
  have hKN : K<N := by
    by_contra! hle
    have := Nat.mul_le_mul_right y hle
    omega
  have hdelta : 0<N-K := by omega
  have hdvd : N ≤ y*(N-K) := by
    rw [Nat.mul_sub,Nat.mul_comm y N,Nat.mul_comm y K]
    omega
  have hr : (N+(N-K)-1)/(N-K) ≤ y := (Nat.div_le_iff_le_mul hdelta).mpr (by omega)
  exact ⟨hdelta,roundUp_le hr hmod⟩

private theorem upper_y {a b x y V : ℕ} (hb : 0<b) (hx : 0<x) (hy : 1<y)
    (hmod : y%30=11) (hV : y≤V) (h : 1 ≤ (a:ℚ)/b * componentAbundancy x 4 * primeAbundancyLimit y) :
    let N := b*x^4
    let D := N-a*prefixQuartic x
    y ≤ roundDownEleven (if D=0 then V else min V (N/D)) := by
  have hprod : 0<b*x^4*(y-1) := Nat.mul_pos (Nat.mul_pos hb (pow_pos hx _)) (by omega)
  rw [index_as_fraction hx,le_div_iff₀ (by exact_mod_cast hprod),one_mul] at h
  have hc : b*x^4*(y-1) ≤ a*prefixQuartic x*y := by exact_mod_cast h
  let N := b*x^4
  let K := a*prefixQuartic x
  change N*(y-1) ≤ K*y at hc
  have hsum : N*(y-1)+N=N*y := by rw [← Nat.mul_succ,show (y-1).succ=y by omega]
  have hr : y ≤ (if N-K=0 then V else min V (N/(N-K))) := by
    split
    · exact hV
    · rename_i hne
      apply le_min hV ((Nat.le_div_iff_mul_le (by omega)).mpr ?_)
      rw [Nat.mul_sub,Nat.mul_comm y N,Nat.mul_comm y K]
      omega
  exact le_roundDown hr hmod

/-- A successful crossing certificate excludes a proposed cofactor and exponent.
The two inequalities use the exact quartic component index at x. -/
theorem quarticCrossing_sound {cN cD dN dD M k L Z V n x y : ℕ}
    (test : quarticCrossing cN cD dN dD M k L Z V n = true)
    (hcD : 0<cD) (hdD : 0<dD) (hx : 1<x) (hy : 1<y)
    (hxL : L ≤ x) (hxZ : x ≤ Z) (hyV : y ≤ V)
    (hx6 : x%6=5) (hy30 : k ≠ 0 → y%30=11)
    (hlo : (cN:ℚ)/cD * componentAbundancy x 4 * primeAbundancyLimit y ≤ 1)
    (hhi : 1 ≤ (dN:ℚ)/dD * componentAbundancy x 4 * primeAbundancyLimit y) :
    prefixQuartic x ≠ M*y^k := by
  intro he
  by_cases hk : k=0
  · rw [hk,pow_zero,mul_one] at he
    simp only [quarticCrossing,ite_eq_left hk,decide_eq_true_eq] at test
    obtain ⟨hlo4,hhi4,hno⟩ := test
    rw [quartic_root_unique (by omega) he hlo4 hhi4] at hno
    exact hno ⟨hxL,hxZ,hx6,he⟩
  simp only [quarticCrossing,ite_eq_right hk,decide_eq_true_eq] at test
  obtain ⟨hn,left,right⟩ := test
  have hlim : 0 ≤ primeAbundancyLimit y := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  by_cases hxn : x≤n
  · have mono := componentAbundancy_antitone (by omega : 0<x) hxn 4
    have hh : (cN:ℚ)/cD * componentAbundancy n 4 * primeAbundancyLimit y ≤ 1 := by
      apply le_trans _ hlo
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mono (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hlim
    obtain ⟨hD,hl⟩ := lower_y hcD (by omega) hy (hy30 hk) hh
    rcases left with h | h | h
    · omega
    · omega
    · have h1 := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hl k)
      have h2 := quartic_mono hxn
      omega
  · have hnx : n+6 ≤ x := by omega
    have mono := componentAbundancy_antitone (by omega : 0<n+6) hnx 4
    have hh : 1 ≤ (dN:ℚ)/dD * componentAbundancy (n+6) 4 * primeAbundancyLimit y := by
      apply hhi.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mono (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hlim
    have hh' := upper_y hdD (by omega) hy (hy30 hk) hyV hh
    rcases right with h | h
    · omega
    · have h1 := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hh' k)
      have h2 := quartic_mono hnx
      omega

end OddPerfect.FiveThirds
