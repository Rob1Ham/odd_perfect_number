module

public import OddPerfect.FiveThirdsOrdinaryHitting
public import OddPerfect.FiveThirdsSurplusSieve
import all OddPerfect.FiveThirdsSurplusSieve
import all OddPerfect.FiveThirdsSurplusEligible
import all OddPerfect.FiveThirdsThreeHighClosure
import all OddPerfect.PomeranceAbundancy
import Mathlib.Data.Rat.BigOperators

/-!
# A uniformly bounded set of 1,252 ordinary divisors from sieve convergence

BRANCH_MAP: ROOT. Closure argument: Reduce the exact-five two-high branch
to supports with at least 1,252 ordinary prime bases in one fixed interval,
conditional on convergence of the six-class reciprocal series.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_prefix : 1000000*(∏q∈sieveIndexPrefix,q)<1110997*(∏q∈sieveIndexPrefix,(q-1)) := by
  decide +kernel

private theorem prefix_bound {N p : ℕ} (c : FiveThirdsSupplierChain N p)
    (Y : Finset ℕ) (sub : Y⊆forkOrdinary N p) (size : Y.card≤1251) :
    (∏x∈Y,primeAbundancyLimit x)<(1110997/1000000:ℚ) := by
  obtain ⟨card,_,bounds,_,_⟩ := numerical_prefixes
  apply cut_product (b:=51239) (P:=1110997) (D:=1000000) (by decide) (by decide) Y sieveIndexPrefix
    (size.trans card.ge) _ bounds small_prefix
  intro x hx hi
  obtain ⟨xp,lo,ok⟩ := ordinary_eligible c (sub hx)
  exact sieveIndexPrefix_mem xp lo hi ok

private theorem tail_bound {Z : Finset ℕ} (prime : ∀x∈Z,1<x)
    (small : (∑x∈Z,(x:ℚ)⁻¹)≤1/1000000) :
    (∏x∈Z,primeAbundancyLimit x)≤(1000000/999999:ℚ) := by
  have frac := product_one_sub_errors Z (fun x => (x:ℚ)⁻¹) (fun x hx => inverse_mem_unit (prime x hx))
  have floor : (999999/1000000:ℚ)≤∏x∈Z,(1-(x:ℚ)⁻¹) := by linarith
  have cancel : (∏x∈Z,primeAbundancyLimit x)*(∏x∈Z,(1-(x:ℚ)⁻¹))=1 := by
    rw [←prod_mul_distrib]
    exact prod_eq_one fun x hx => limit_mul_inverse (prime x hx)
  have nonneg : 0≤∏x∈Z,primeAbundancyLimit x := prod_nonneg fun x _ =>
    div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg (x-1))
  have ub := mul_le_mul_of_nonneg_left floor nonneg
  rw [cancel] at ub
  linarith

theorem exists_bounded_ordinary_core_of_summable
    (hs : Summable ({x : ℕ | squareSieveAdmissible x}.indicator (fun x => (x:ℝ)⁻¹))) :
    ∃ B : ℕ, ∀ (N p : ℕ), FiveThirdsSupplierChain N p →
      1252≤((forkOrdinary N p).filter (·≤B)).card := by
  obtain ⟨S,small⟩ := summable_iff_vanishing_norm.mp hs (1/1000000) (by norm_num)
  let B := S.sup id
  refine ⟨B,fun N p c => ?_⟩
  let X := forkOrdinary N p
  let Y := X.filter (·≤B)
  let Z := X \ Y
  have sub : Y⊆X := filter_subset _ _
  have pr (x : ℕ) (hx : x∈X) := (ordinary_eligible c hx).1.one_lt
  have sep : Disjoint Z S := disjoint_left.mpr (by
    intro x hx hit
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,le_sup (f:=id) hit⟩))
  have sm := small _ sep
  have en : (∑x∈Z,(x:ℝ)⁻¹)<1/1000000 := by
    have changeSum : (∑x∈Z,{n : ℕ | squareSieveAdmissible n}.indicator (fun n => (n:ℝ)⁻¹) x)=∑x∈Z,(x:ℝ)⁻¹ :=
      sum_congr rfl fun x hx => Set.indicator_of_mem
        (show x∈{n : ℕ | squareSieveAdmissible n} from c.ordinary_square_sieve_admissible (mem_sdiff.mp hx).1) _
    rw [changeSum,Real.norm_eq_abs] at sm
    exact (le_abs_self _).trans_lt sm
  have casted : ((∑x∈Z,(x:ℚ)⁻¹ : ℚ):ℝ)≤((1/1000000:ℚ):ℝ) := by
    push_cast
    exact en.le
  have tail := tail_bound (fun x hx => pr x (mem_sdiff.mp hx).1) (Rat.cast_le.mp casted)
  by_contra! few
  have hY := prefix_bound c Y sub (by change Y.card<1252 at few; omega)
  have total := c.ordinary_index_gt.trans_le (prod_le_prod₀
    (fun x _ => zero_le_one.trans (one_le_componentAbundancy x 2)) (fun x hx => comp_le_lim (pr x hx)))
  change (1111/1000:ℚ)<∏x∈X,primeAbundancyLimit x at total
  rw [←prod_sdiff (f:=primeAbundancyLimit) sub] at total
  have Ynonneg : 0≤∏x∈Y,primeAbundancyLimit x := prod_nonneg fun x _ =>
    div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg (x-1))
  have ub := mul_le_mul_of_nonneg_right tail Ynonneg
  change (1111/1000:ℚ)<(∏x∈Z,primeAbundancyLimit x)*(∏x∈Y,primeAbundancyLimit x) at total
  linarith

end OddPerfect.FiveThirds
