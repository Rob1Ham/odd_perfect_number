module

public import OddPerfect.FiveThirdsBrunResidues
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.NormNum

/-!
# Weighted prime count for the square-component sieve

BRANCH_MAP: ROOT. Closure argument: Bound the eligible ordinary prime count
by a convergent reciprocal sieve, so every exact-five two-high candidate
intersects a fixed finite set of ordinary bases.

Every prime has weight one. The six reduced classes in the avoidance
theorem have two additional excluded residues, so their weight is three.
Their contribution to the limiting count is twice six divided by φ(105).
-/

public section
namespace OddPerfect.FiveThirds
open Filter Finset
open scoped Topology

/-- Number of excluded residues at a prime, extended by zero to nonprimes. -/
noncomputable def brunPrimeWeight (n : ℕ) : ℝ :=
  if n.Prime then (if n % 105 ∈ squareSieveResidues105 then 3 else 1) else 0

/-- On primes the weight counts the actual excluded residues of the local test. -/
theorem brunPrimeWeight_eq_card {r : ℕ} (hr : r.Prime) :
    brunPrimeWeight r = ((brunBadResidues r).card : ℝ) := by
  rw [brun_bad_residues_card hr]
  by_cases h : r % 105 ∈ squareSieveResidues105 <;> norm_num [brunPrimeWeight, hr, h]

theorem brunPrimeWeight_nonneg (n : ℕ) : 0 ≤ brunPrimeWeight n := by
  by_cases h : n.Prime
  · rw [brunPrimeWeight_eq_card h]
    exact Nat.cast_nonneg _
  · simp [brunPrimeWeight, h]

private noncomputable def classWeight (q a n : ℕ) : ℝ :=
  if n.Prime ∧ n ≡ a [MOD q] then 1 else 0

private theorem classWeight_count (q a l : ℕ) :
    (∑ n ∈ Icc 0 l, classWeight q a n) =
      (#{n ∈ Ioc 0 l | n.Prime ∧ n ≡ a [MOD q]} : ℝ) := by
  rw [← add_sum_Ioc_eq_sum_Icc (f := classWeight q a) (Nat.zero_le l)]
  simp [classWeight, Nat.not_prime_zero]

private theorem residues105_facts :
    ∀ a ∈ squareSieveResidues105, a < 105 ∧ a.Coprime 105 := by decide

private theorem primeWeight_decomposition (n : ℕ) :
    brunPrimeWeight n = classWeight 1 0 n +
      2 * ∑ a ∈ squareSieveResidues105, classWeight 105 a n := by
  by_cases hp : n.Prime
  · have eq : (∑ a ∈ squareSieveResidues105, classWeight 105 a n) =
        if n % 105 ∈ squareSieveResidues105 then 1 else 0 := by
      calc
        _ = ∑ a ∈ squareSieveResidues105, if n % 105 = a then (1 : ℝ) else 0 := by
          apply sum_congr rfl
          intro a ha
          simp [classWeight, hp, Nat.ModEq, Nat.mod_eq_of_lt (residues105_facts a ha).1]
        _ = _ := by simp
    rw [eq]
    by_cases hm : n % 105 ∈ squareSieveResidues105 <;>
      norm_num [brunPrimeWeight, classWeight, hp, hm, Nat.modEq_one]
  · simp [brunPrimeWeight, classWeight, hp]

/-- With all primes counted once and the six selected reduced classes counted
twice more, the cumulative weight through `t` has leading term
`(5/4) * t / log t`. -/
theorem brun_prime_count_limit :
    Tendsto (fun t : ℝ => (∑ n ∈ Icc 0 ⌊t⌋₊, brunPrimeWeight n) * Real.log t / t)
      atTop (𝓝 (5/4 : ℝ)) := by
  let H (q a : ℕ) (t : ℝ) := (∑ n ∈ Icc 0 ⌊t⌋₊, classWeight q a n) * Real.log t / t
  have progression (q a : ℕ) [NeZero q] (ha : a.Coprime q) :
      Tendsto (H q a) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
    simpa only [H, classWeight_count] using Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha
  have special := tendsto_finsetSum squareSieveResidues105
    (fun a ha => progression 105 a (residues105_facts a ha).2)
  have mass (t : ℝ) : (∑ n ∈ Icc 0 ⌊t⌋₊, brunPrimeWeight n) =
      (∑ n ∈ Icc 0 ⌊t⌋₊, classWeight 1 0 n) +
      2 * ∑ a ∈ squareSieveResidues105, ∑ n ∈ Icc 0 ⌊t⌋₊, classWeight 105 a n := by
    simp_rw [primeWeight_decomposition]
    rw [sum_add_distrib, ← mul_sum, sum_comm]
  have density : ((1 : ℕ).totient : ℝ)⁻¹ +
      2 * (∑ _a ∈ squareSieveResidues105, ((105 : ℕ).totient : ℝ)⁻¹) = 5/4 := by
    rw [sum_const, show squareSieveResidues105.card = 6 by decide,
      show (105 : ℕ).totient = 48 by decide]
    norm_num
  rw [← density]
  apply ((progression 1 0 (by decide)).add (special.const_mul 2)).congr
  intro t
  change H 1 0 t + 2 * (∑ a ∈ squareSieveResidues105, H 105 a t) = _
  rw [mass]
  simp only [H, div_eq_mul_inv, add_mul, mul_assoc, sum_mul]

/-- Explicit two-sided count estimates for Abel summation. -/
theorem brun_prime_count_eventually {lo hi : ℝ}
    (hlo : lo < 5/4) (hhi : 5/4 < hi) :
    ∀ᶠ t : ℝ in atTop, lo*t/Real.log t ≤ (∑ n ∈ Icc 0 ⌊t⌋₊, brunPrimeWeight n) ∧
      (∑ n ∈ Icc 0 ⌊t⌋₊, brunPrimeWeight n) ≤ hi*t/Real.log t := by
  filter_upwards [brun_prime_count_limit.eventually_const_lt hlo,
    brun_prime_count_limit.eventually_lt_const hhi, eventually_gt_atTop (1 : ℝ)] with t hl hu ht
  have ht0 := zero_lt_one.trans ht
  have hlog := Real.log_pos ht
  exact ⟨(div_le_iff₀ hlog).mpr ((le_div_iff₀ ht0).mp hl.le),
    (le_div_iff₀ hlog).mpr ((div_le_iff₀ ht0).mp hu.le)⟩

end OddPerfect.FiveThirds
