module

public import OddPerfect.FiveThirdsIntervalArithmetic
public import OddPerfect.FiveThirdsIntervalThree
import Mathlib.Tactic.NormNum

/-!
# Enumeration of small residual supports

BRANCH_MAP: A1.
Closure: Enumerate small supports at the large-prime cutoff.
-/

public section
namespace OddPerfect.FiveThirds

open SpoofBox IntervalCheck

private theorem sparse_cover {e : ℕ → ℕ} {p : ℕ} {b : Bool}
    (had : admissible e p) (h83 : b=true → p=83 → e p≠4) :
    ∃ z ∈ sparseChoices b p, 0 < z.1.den ∧ 0 < z.2.den ∧
      z.1.value ≤ componentAbundancy p (e p) ∧ componentAbundancy p (e p) ≤ z.2.value := by
  have hp : 1 < p := by have := had.1; omega
  have had' := had
  obtain ⟨_,_,_,_,_,he,hmod,hfive⟩ := had'
  have pos (i : ℕ) : 0 < (finite p i).den :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp) (pow_pos (by omega) _)
  have upos : 0 < (up p).den := Nat.sub_pos_of_lt hp
  have below (i : ℕ) (hi : i ≤ e p) : (finite p i).value ≤ componentAbundancy p (e p) := by
    rw [finite,geometric_value hp]
    exact (componentAbundancy_strictMono hp.le).monotone hi
  have upper : componentAbundancy p (e p) ≤ (up p).value := by
    simpa [up,Ratio.limit,Ratio.value,Nat.cast_sub hp.le] using (componentAbundancy_lt_limit hp (e p)).le
  by_cases hf : p = (if b then 59 else 29)
  · simpa only [sparseChoices,ite_eq_left hf] using choices_cover had h83
  by_cases hs : (if b then [59,89,107,113] else [29,47,59,263]).contains p = true
  · simp only [sparseChoices,ite_eq_right hf,ite_eq_left hs]
    by_cases h : e p = 4
    · exact ⟨(finite p 4,finite p 4),by simp,pos 4,pos 4,below 4 he,by rw [finite,geometric_value hp,h]⟩
    · exact ⟨(finite p 6,up p),by simp,pos 6,upos,below 6 (by omega),upper⟩
  by_cases hn : p%5 = 1 ∨ (b=true ∧ p=83)
  · simp only [sparseChoices,ite_eq_right hf,ite_eq_right hs,ite_eq_left hn]
    have h : e p ≠ 4 := by
      intro h
      rcases hn with h5|hb
      · exact hfive ⟨h5,by simp [h]⟩
      · exact h83 hb.1 hb.2 h
    exact ⟨(finite p 6,up p),by simp,pos 6,upos,below 6 (by omega),upper⟩
  · simp only [sparseChoices,ite_eq_right hf,ite_eq_right hs,ite_eq_right hn]
    exact ⟨(finite p 4,up p),by simp,pos 4,upos,below 4 he,upper⟩


theorem sparse_result {b : Bool} {start : ℕ} {xs : List ℕ} (e : ℕ → ℕ)
    (hsort : xs.Pairwise (· < ·)) (hall : ∀ p ∈ xs, admissible e p)
    (hlo : componentAbundancy 131 10 * componentAbundancy 21491 28 *
      (xs.map (fun p => componentAbundancy p (e p))).prod < (2950753/2815321:ℚ))
    (hhi : (2950753/2815321:ℚ) < primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit 7000000000000 * (xs.map (fun p => componentAbundancy p (e p))).prod)
    (hm : ∀ p ∈ xs, start < p) (h83 : ∀ p ∈ xs, b=true → p=83 → e p≠4)
    (hc : sparseCheck b xs.length start) : xs = [29,251,5231,5792789] := by
  have ha : ∀ p ∈ xs, 29 ≤ p ∧ p.Prime ∧ p%6=5 ∧ p≠131 ∧ p≠21491 ∧ 1 ≤ e p := by
    intro p hp
    obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := hall p hp
    exact ⟨h1,h2,h3,h4,h5,by omega⟩
  have h := partial_index_certificate hc rfl hsort hm ha
    (fun p hp => sparse_cover (hall p hp) (h83 p hp)) (by decide) (by decide)
  have mul (a b : Ratio) : (mulR a b).value = a.value * b.value := by
    simp only [mulR,Ratio.value,Nat.cast_mul,div_mul_div_comm]
  have hl : lowerStart.value = (2815321/2950753:ℚ) * componentAbundancy 131 10 * componentAbundancy 21491 28 := by
    rw [lowerStart,mul,mul,finite,finite,geometric_value (by decide),geometric_value (by decide)]
    norm_num [normalizer,Ratio.value]
  have hu : upperStart.value = (2815321/2950753:ℚ) * primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit 7000000000000 := by
    rw [upperStart,mul,mul,mul]
    norm_num [normalizer,Ratio.value,up,Ratio.limit,primeAbundancyLimit]
  have prod_nonneg (ys : List ℕ) : 0 ≤ (ys.map (fun p => componentAbundancy p (e p))).prod := by
    induction ys with
    | nil => simp
    | cons p ys ih =>
      exact mul_nonneg (zero_le_one.trans (one_le_componentAbundancy p _)) ih
  have nonneg := prod_nonneg xs
  have hL : closedLower.value ≤ lowerStart.value := by decide +kernel
  have hU : upperStart.value ≤ closedUpper.value := by decide +kernel
  apply beq_iff_eq.mp
  apply h
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hL nonneg)
    rw [hl]
    linarith only [hlo]
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hU nonneg)
    rw [hu]
    linarith only [hhi]

/-- The only possible four-free-base list at the seven-trillion cutoff. -/
theorem large_prime_interval_cover {xs : List ℕ} (e : ℕ → ℕ) (hsort : xs.Pairwise (· < ·))
    (hall : ∀ p ∈ xs, 29 ≤ p ∧ p.Prime ∧ p%6 = 5 ∧ p ≠ 131 ∧ p ≠ 21491 ∧ 4 ≤ e p ∧
      (e p%6 = 0 ∨ e p%6 = 4) ∧ ¬(p%5 = 1 ∧ 5 ∣ e p + 1))
    (hlo : componentAbundancy 131 10 * componentAbundancy 21491 28 *
      (xs.map (fun p => componentAbundancy p (e p))).prod < (2950753/2815321:ℚ))
    (hhi : (2950753/2815321:ℚ) < primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit 7000000000000 * (xs.map (fun p => componentAbundancy p (e p))).prod)
    (hlen : xs.length ≤ 4) : xs = [29,251,5231,5792789] := by
  by_cases h4 : xs.length = 4
  · apply sparse_result (start:=28) (b:=false) e hsort hall hlo hhi
      (fun p hp => by have := (hall p hp).1; omega) (by simp)
    rw [h4]
    exact checked_sparse_four
  · exact (large_prime_interval_three e hsort hall hlo hhi (by omega)).elim

end OddPerfect.FiveThirds
