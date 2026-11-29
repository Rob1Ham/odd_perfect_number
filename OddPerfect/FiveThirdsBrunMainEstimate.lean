module

public import OddPerfect.FiveThirdsBrunFiniteBound
public import OddPerfect.FiveThirdsBrunPrimeCounts
public import OddPerfect.FiveThirdsBrunHarmonic
import all OddPerfect.FiveThirdsBrunFiniteBound
import all OddPerfect.FiveThirdsBrunPrimeCounts
import all OddPerfect.FiveThirdsBrunHarmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Brun products at dyadic sieve cutoffs

BRANCH_MAP: ROOT. Bound the eligible ordinary prime count by a convergent
reciprocal sieve, so every exact-five two-high candidate intersects a fixed
finite set of ordinary bases.

At z = 2^(m^15), the logarithm of the logarithm of z is exactly
15 log m + log(log 2). The prime-count constants 6/5 and 4 therefore give
the powers 18 and 120 in the two product estimates.
-/

public section
namespace OddPerfect.FiveThirds
open Finset Real Filter

/-- The local residue fractions sum to the weighted prime harmonic sum. -/
theorem brun_density_sum_eq_harmonic (z : ℕ) :
    (∑ r ∈ Nat.primesLE z, brunLocalDensity brunBadResidues r) =
      brunHarmonic brunPrimeWeight z := by
  classical
  rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter, brunHarmonic, Nat.floor_natCast]
  apply sum_congr rfl
  intro r _
  by_cases hr : r.Prime
  · rw [ite_eq_left hr, brunPrimeWeight_eq_card hr, brunLocalDensity, div_eq_inv_mul]
  · simp [hr, brunPrimeWeight]

private theorem product_controls (z : ℕ) :
    let I := Nat.primesLE z
    let g := brunLocalDensity brunBadResidues
    (∏ r ∈ I, (1-g r)) ≤ exp (-brunHarmonic brunPrimeWeight z) ∧
      (∏ r ∈ I, (1+2*g r)) ≤ exp (2*brunHarmonic brunPrimeWeight z) := by
  let g := brunLocalDensity brunBadResidues
  have small (r : ℕ) (hr : r∈Nat.primesLE z) : g r ≤ 1 := by
    have prime := Nat.prime_of_mem_primesLE hr
    let : NeZero r := ⟨prime.ne_zero⟩
    have card : (brunBadResidues r).card ≤ r := by
      simpa [ZMod.card] using (brunBadResidues r).card_le_univ
    apply (div_le_iff₀ (by exact_mod_cast prime.pos : (0 : ℝ)<r)).mpr
    simpa using (show ((brunBadResidues r).card : ℝ) ≤ r by exact_mod_cast card)
  rw [← brun_density_sum_eq_harmonic]
  constructor
  · calc (∏ r ∈ Nat.primesLE z, (1-g r)) ≤ ∏ r ∈ Nat.primesLE z, exp (-g r) :=
           prod_le_prod₀ (fun r hr => sub_nonneg.mpr (small r hr))
            (fun r _ => by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-g r))
         _ = _ := by rw [← Real.exp_sum, sum_neg_distrib]
  · calc (∏ r ∈ Nat.primesLE z, (1+2*g r)) ≤ exp (∑ r ∈ Nat.primesLE z, 2*g r) :=
           Real.prod_one_add_le_exp_sum _ (fun r => mul_nonneg (by norm_num)
             (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
         _ = _ := by rw [mul_sum]

private theorem dyadic_loglog {m : ℕ} (hm : 0<m) :
    log (log ((2^(m^15) : ℕ) : ℝ)) = 15*log (m:ℝ) + log (log 2) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow,
    Real.log_mul (pow_ne_zero 15 (by exact_mod_cast hm.ne'))
      (Real.log_pos (by norm_num : (1:ℝ)<2)).ne', Real.log_pow]
  norm_num

/-- The two sieve products at z = 2^(m^15) satisfy simultaneous bounds with a
single absolute constant and exponents independent of every candidate. -/
theorem brun_dyadic_product_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      let I := Nat.primesLE (2^(m^15))
      let g := brunLocalDensity brunBadResidues
      (∏ r ∈ I, (1-g r)) ≤ C/(m:ℝ)^18 ∧
        (∏ r ∈ I, (1+2*g r)) ≤ C*(m:ℝ)^120 := by
  obtain ⟨a,b,est⟩ := brun_harmonic_from_counts brunPrimeWeight brunPrimeWeight_nonneg
    (lo:=6/5) (hi:=4) (by norm_num) (brun_prime_count_eventually (by norm_num) (by norm_num))
  obtain ⟨T, limits⟩ := eventually_atTop.mp est
  let c₁ := -a-(6/5)*log (log 2)
  let c₂ := 2*b+8*log (log 2)
  let C := max (exp c₁) (exp c₂)
  have lower : exp c₁ ≤ C := le_max_left _ _
  have upper : exp c₂ ≤ C := le_max_right _ _
  refine ⟨C,(exp_pos _).trans_le lower,?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt T
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop (0:ℕ)] with m hM' hm
  let z := 2^(m^15)
  have hzm : m ≤ z := (Nat.le_self_pow (by decide : 15≠0) m).trans Nat.lt_two_pow_self.le
  have ht : T ≤ (z:ℝ) := hM.le.trans (by exact_mod_cast hM'.trans hzm)
  obtain ⟨lo,hi⟩ := limits z ht
  have lz : log (log (z:ℝ))=15*log (m:ℝ)+log (log 2) := dyadic_loglog hm
  rw [lz] at lo hi
  have neg : -brunHarmonic brunPrimeWeight z ≤ c₁-18*log (m:ℝ) := by dsimp [c₁]; linarith
  have pos : 2*brunHarmonic brunPrimeWeight z ≤ c₂+120*log (m:ℝ) := by dsimp [c₂]; linarith
  have hmpos : (0:ℝ)<m := by exact_mod_cast hm
  have power (k : ℕ) : exp ((k:ℝ)*log (m:ℝ))=(m:ℝ)^k := by
    rw [Real.exp_nat_mul, Real.exp_log hmpos]
  obtain ⟨first,second⟩ := product_controls z
  constructor
  · apply first.trans ((Real.exp_le_exp.mpr neg).trans ?_)
    rw [Real.exp_sub, show exp (18*log (m:ℝ))=(m:ℝ)^18 from power 18]
    exact div_le_div_of_nonneg_right lower (pow_nonneg hmpos.le _)
  · apply second.trans ((Real.exp_le_exp.mpr pos).trans ?_)
    rw [Real.exp_add, show exp (120*log (m:ℝ))=(m:ℝ)^120 from power 120]
    exact mul_le_mul_of_nonneg_right upper (pow_nonneg hmpos.le _)

end OddPerfect.FiveThirds
