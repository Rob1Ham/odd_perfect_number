module

public import OddPerfect.FiveThirdsBrunFiniteBound
public import OddPerfect.FiveThirdsBrunDyadic
public import OddPerfect.FiveThirdsBrunMainEstimate
public import OddPerfect.FiveThirdsBrunAbsorb
public import OddPerfect.FiveThirdsOrdinaryCore
import all OddPerfect.FiveThirdsBrunFiniteBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Convergence of the ordinary square-prime reciprocal sieve

BRANCH_MAP: ROOT. Closure argument: Bound the eligible ordinary prime count
by a convergent reciprocal sieve, so every exact-five two-high candidate
intersects a fixed finite set of ordinary bases.

At endpoint 2^(n+1) use the sieving primes through 2^(m^15) and truncate at
2m. The following estimate combines the product, truncation, and rounding
terms before invoking the summability theorem for dyadic intervals.
-/

public section
namespace OddPerfect.FiveThirds
open Finset Filter

private theorem normalize_dyadic_sieve {m n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hm : 0 < m)
    (h18 : (m : ℝ)^18 ≤ (2 : ℝ)^m) (h138 : (m : ℝ)^138 ≤ (2 : ℝ)^m)
    (rounding : ((2 : ℝ)^(m^15)+(((2 : ℝ)^(m^15))^(2*m))^2)/(2 : ℝ)^n ≤ 2/(2 : ℝ)^m)
    (products : let I := Nat.primesLE (2^(m^15))
                let g := brunLocalDensity brunBadResidues
                (∏ r ∈ I, (1-g r)) ≤ C/(m : ℝ)^18 ∧
                (∏ r ∈ I, (1+2*g r)) ≤ C*(m : ℝ)^120) :
    ((brunAdmissibleBelow (2^(n+1))).card : ℝ)/(2:ℝ)^n ≤ (4*C+2)/(m:ℝ)^18 := by
  let I := Nat.primesLE (2^(m^15))
  let g := brunLocalDensity brunBadResidues
  let P := ∏ r ∈ I, (1-g r)
  let Q := ∏ r ∈ I, (1+2*g r)
  obtain ⟨hP,hQ⟩ := products
  change P ≤ _ at hP
  change Q ≤ _ at hQ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have ev : Even (2*m) := ⟨m, two_mul m⟩
  have finite := brun_admissible_bound (2^(n+1))
    (z := 2^(m^15)) (Nat.one_le_pow _ _ (by decide)) ev
  change ((brunAdmissibleBelow (2^(n+1))).card : ℝ) ≤ ((2^(m^15) : ℕ) : ℝ) +
      ((2^(n+1) : ℕ) : ℝ) * (P + Q / (2:ℝ)^(2*m+1)) +
        ((((2^(m^15) : ℕ) : ℝ))^(2*m))^2 at finite
  push_cast at finite
  have grow : (m : ℝ)^138 ≤ (2 : ℝ)^(2*m+1) :=
    h138.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have Qsmall : Q/(2:ℝ)^(2*m+1) ≤ C/(m:ℝ)^18 := by
    apply (div_le_div_of_nonneg_right hQ (by positivity : 0 ≤ (2 : ℝ)^(2*m+1))).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left grow hC
  have error : 2/(2:ℝ)^m ≤ 2/(m:ℝ)^18 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h18
  calc
    _ ≤ _ := div_le_div_of_nonneg_right finite (by positivity : (0 : ℝ) ≤ 2^n)
    _ = 2*(P + Q/(2:ℝ)^(2*m+1)) +
        ((2:ℝ)^(m^15)+(((2:ℝ)^(m^15))^(2*m))^2)/(2:ℝ)^n := by
      rw [pow_succ (2:ℝ) n]
      field_simp
      ring
    _ ≤ 2*(C/(m:ℝ)^18 + C/(m:ℝ)^18) + 2/(m:ℝ)^18 :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hP Qsmall) (by norm_num))
        (rounding.trans error)
    _ = _ := by ring

/-- The normalized count of all admissible primes below each dyadic endpoint.
The estimate is uniform for every exponent at least the lower block endpoint. -/
theorem brun_dyadic_admissible_count :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m^17 ≤ n →
      ((brunAdmissibleBelow (2^(n+1))).card : ℝ)/(2:ℝ)^n ≤ D/(m:ℝ)^18 := by
  obtain ⟨C, hC, products⟩ := brun_dyadic_product_bounds
  refine ⟨4*C+2, by positivity, ?_⟩
  filter_upwards [products, brun_eventually_pow_le_two_pow 18,
    brun_eventually_pow_le_two_pow 138, eventually_ge_atTop 8] with m hprod h18 h138 hm
  intro n hn
  exact normalize_dyadic_sieve hC.le (by omega) h18 h138 (brun_dyadic_rounding hm hn) hprod

/-- The reciprocals of all primes admissible for an ordinary component are summable. -/
theorem summable_square_sieve_admissible :
    Summable ({x : ℕ | squareSieveAdmissible x}.indicator (fun x => (x:ℝ)⁻¹)) := by
  classical
  obtain ⟨D, hD, counts⟩ := brun_dyadic_admissible_count
  have matchWeights : {x : ℕ | squareSieveAdmissible x}.indicator (fun x => (x:ℝ)⁻¹) =
      (fun x : ℕ => if squareSieveAdmissible x then (x:ℝ)⁻¹ else 0) := by
    funext x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [matchWeights]
  apply brun_dyadic_summable squareSieveAdmissible hD.le
  filter_upwards [counts] with m hm
  intro n hn _
  exact hm n hn

/-- One absolute bound contains an ordinary divisor of every supplier chain. -/
theorem exists_bounded_ordinary :
    ∃ B : ℕ, ∀ N p : ℕ, FiveThirdsSupplierChain N p → ∃ x ∈ forkOrdinary N p, x ≤ B :=
  exists_bounded_ordinary_of_summable summable_square_sieve_admissible

/-- A common finite interval in fact contains at least 1,252 distinct ordinary
prime divisors of each supplier chain. -/
theorem exists_bounded_ordinary_core :
    ∃ B : ℕ, ∀ N p : ℕ, FiveThirdsSupplierChain N p →
      1252 ≤ ((forkOrdinary N p).filter (· ≤ B)).card :=
  exists_bounded_ordinary_core_of_summable summable_square_sieve_admissible

/-- In the original odd-perfect-number hypotheses the same uniform interval
contains 1,252 prime bases having exponent exactly two. -/
theorem exists_bounded_square_divisors_two_high :
    ∃ B : ℕ, ∀ N : ℕ, Odd N → N.Perfect → N.factorization 5 = 1 →
      (N.primeFactors.filter fun q => 4 ≤ N.factorization q).card ≤ 2 →
      1252 ≤ (N.primeFactors.filter fun q => 1000 < q ∧ q ≤ B ∧ N.factorization q = 2).card := by
  obtain ⟨B, bound⟩ := exists_bounded_ordinary_core
  refine ⟨B, ?_⟩
  intro N ho hN h5 cap
  obtain ⟨p, chain⟩ := exists_five_thirds_supplier_chain ho hN h5 cap
  apply (bound N p chain).trans (card_le_card ?_)
  intro q hq
  obtain ⟨hqf, hB⟩ := mem_filter.mp hq
  obtain ⟨hqN, hne⟩ := mem_sdiff.mp hqf
  simp only [mem_insert, mem_singleton, not_or] at hne
  exact mem_filter.mpr ⟨hqN, chain.ordinary_above_thousand q hqf, hB,
    chain.square (Nat.dvd_of_mem_primeFactors hqN) (Nat.prime_of_mem_primeFactors hqN)
      hne.1 hne.2.1 hne.2.2⟩

end OddPerfect.FiveThirds
