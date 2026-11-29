module

public import OddPerfect.FiveThirdsResidualRank
import all OddPerfect.FiveThirdsResidualRank
import all OddPerfect.FiveThirdsThreeHighClosure
import all OddPerfect.FiveThirdsSquareGridBound
import all OddPerfect.PomeranceAbundancy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Abundancy from a bounded exceptional set and six indexed families

BRANCH_MAP: ROOT. Closure argument: Exclude the whole family k−2v≤63 at
arbitrary v and E by bounding the ordinary abundancy from the sizes of its
forced recipients and pure powers.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

/-- Lower bounds on square bases in the four families indexed by a large
supplier order and the two families indexed by a pure output power. -/
@[expose] def surplusDenom (z : Fin 6 × ℕ) : ℕ :=
  match z.1.val with
  | 0 => 3^(7+z.2)
  | 1 => 2*3^(7+z.2)
  | 2 => 3*3^(7+z.2)
  | 3 => 5*3^(7+z.2)
  | _ => 100^(2+z.2)

private def firstWeight : Fin 6 → ℚ :=
  ![1/2187,1/4374,1/6561,1/10935,1/10000,1/10000]

private def decay : Fin 6 → ℚ := ![1/3,1/3,1/3,1/3,1/100,1/100]

private theorem denom_pos (z : Fin 6 × ℕ) : 0<surplusDenom z := by
  obtain ⟨i,t⟩ := z
  fin_cases i <;> simp [surplusDenom]

private theorem inv_denom (i : Fin 6) (t : ℕ) :
    (surplusDenom (i,t):ℚ)⁻¹=firstWeight i*(decay i)^t := by
  fin_cases i <;> norm_num [surplusDenom,firstWeight,decay,pow_add,div_pow,mul_inv_rev,one_div] <;> ring

private theorem label_weight_sum (Z : Finset (Fin 6 × ℕ)) :
    (∑ z∈Z,(surplusDenom z:ℚ)⁻¹) ≤ 3841/2405700 := by
  let n := Z.sup Prod.snd+1
  have sub : Z⊆univ ×ˢ range n := fun z hz => mem_product.mpr
    ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.snd) hz))⟩
  have weights (i : Fin 6) : 0≤firstWeight i ∧ 0≤decay i ∧ decay i<1 := by
    fin_cases i <;> norm_num [firstWeight,decay]
  calc
    _ ≤ ∑ z∈univ ×ˢ range n,(surplusDenom z:ℚ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg sub fun z _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    _ = ∑ i : Fin 6,firstWeight i*∑ t∈range n,(decay i)^t := by
      rw [sum_product]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl (fun t _ => inv_denom i t)
    _ ≤ ∑ i : Fin 6,firstWeight i*(1/(1-decay i)) := by
      apply sum_le_sum
      intro i _
      obtain ⟨w0,r0,r1⟩ := weights i
      apply mul_le_mul_of_nonneg_left _ w0
      simpa using geometric_interval_bound r0 r1 (Nat.zero_le n)
    _ = _ := by decide +kernel

private theorem tail_product (Y : Finset ℕ) (large : ∀ x∈Y,1000<x)
    (label : ℕ → Fin 6 × ℕ) (inj : Set.InjOn label (↑Y : Set ℕ))
    (den : ∀ x∈Y,surplusDenom (label x)≤x) :
    (∏ x∈Y,primeAbundancyLimit x) ≤ 600/599 := by
  have small : (∑ x∈Y,(x:ℚ)⁻¹) ≤ 3841/2405700 := calc
    _ ≤ ∑ x∈Y,(surplusDenom (label x):ℚ)⁻¹ := sum_le_sum (fun x hx => inv_anti₀
      (by exact_mod_cast denom_pos (label x)) (by exact_mod_cast den x hx))
    _ = ∑ z∈Y.image label,(surplusDenom z:ℚ)⁻¹ := (sum_image (f:=fun z => (surplusDenom z:ℚ)⁻¹) inj).symm
    _ ≤ _ := label_weight_sum _
  have inv := product_one_sub_errors Y (fun x => (x:ℚ)⁻¹) (fun x hx =>
    inverse_mem_unit (by have := large x hx; omega))
  have lo : (599/600:ℚ) ≤ ∏x∈Y,(1-(x:ℚ)⁻¹) := by linarith
  have cancel : (∏x∈Y,primeAbundancyLimit x)*(∏x∈Y,(1-(x:ℚ)⁻¹))=1 := by
    rw [←prod_mul_distrib]
    exact prod_eq_one (fun x hx => limit_mul_inverse (by have := large x hx; omega))
  have ub := mul_le_mul_of_nonneg_left lo (show 0≤∏x∈Y,primeAbundancyLimit x from
    prod_nonneg fun x _ => div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg (x-1)))
  rw [cancel] at ub
  linarith

private def cover154 : Finset ℕ := cover157.filter (·≤2137)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem cover154_cert : cover154.card=154 ∧
    600000*(∏ q∈cover154,q)<665489*(∏ q∈cover154,(q-1)) := by decide +kernel

private theorem rational_cut154 {a b : ℕ} (pos : 0<b) (bound : 600000*a<665489*b) :
    (a:ℚ)/b<665489/600000 := by
  rw [div_lt_div_iff₀ (by exact_mod_cast pos) (by norm_num)]
  exact_mod_cast (by simpa only [Nat.mul_comm a 600000] using bound : a*600000<665489*b)

set_option maxRecDepth 20000 in
private theorem exceptional_product (S : Finset ℕ) (num : S.card≤154)
    (prime : ∀ q∈S,q.Prime) (large : ∀ q∈S,1000<q) :
    (∏q∈S,primeAbundancyLimit q)<(665489/600000:ℚ) := by
  have ub := prod_primeAbundancyLimit_le_of_cut (b:=2137) (by decide) S cover154
    (num.trans cover154_cert.1.ge) (by
      intro q hq
      obtain ⟨mem,out⟩ := mem_sdiff.mp hq
      exact le_of_not_ge fun hi => out (mem_filter.mpr
        ⟨cover157_mem (prime q mem) (large q mem) (by omega),hi⟩)) (by
      intro q hq
      obtain ⟨old,hi⟩ := mem_filter.mp (mem_sdiff.mp hq).1
      have lo := (mem_Ioc.mp (mem_filter.mp old).1).1
      exact ⟨by omega,hi⟩)
  apply ub.trans_lt
  have pos : 0<∏ q∈cover154,(q-1) := prod_pos (fun q hq => by
    have lo := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    omega)
  have cut := rational_cut154 pos cover154_cert.2
  simpa only [primeAbundancyLimit,prod_div_distrib,Nat.cast_prod] using cut

/-- At most 154 unconstrained primes above 1000 together with an injectively
indexed tail cannot attain the ordinary index required in the two-high case. -/
theorem surplus_index_ceiling (X S : Finset ℕ) (sub : S⊆X) (num : S.card≤154)
    (prime : ∀ x∈X,x.Prime) (large : ∀ x∈X,1000<x) (label : ℕ → Fin 6 × ℕ)
    (inj : Set.InjOn label (↑(X \ S) : Set ℕ)) (den : ∀ x∈X \ S,surplusDenom (label x)≤x) :
    (∏x∈X,componentAbundancy x 2)<(1111/1000:ℚ) := by
  have all : (∏x∈X,componentAbundancy x 2)≤∏x∈X,primeAbundancyLimit x :=
    prod_le_prod₀ (fun x _ => zero_le_one.trans (one_le_componentAbundancy x 2))
      (fun x hx => comp_le_lim (prime x hx).one_lt)
  have small := exceptional_product S num (fun x hx => prime x (sub hx)) (fun x hx => large x (sub hx))
  have rest := tail_product (X \ S) (fun x hx => large x (mem_sdiff.mp hx).1) label inj den
  apply all.trans_lt
  rw [←prod_sdiff (f:=primeAbundancyLimit) sub]
  calc
    _ ≤ (600/599:ℚ)*(∏x∈S,primeAbundancyLimit x) := mul_le_mul_of_nonneg_right rest
      (prod_nonneg fun x _ => div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg (x-1)))
    _ < (600/599:ℚ)*(665489/600000) := mul_lt_mul_of_pos_left small (by norm_num)
    _ = _ := by norm_num

end OddPerfect.FiveThirds
