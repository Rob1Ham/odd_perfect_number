module

public import OddPerfect.FiveThirdsSurplusIndex
public import OddPerfect.FiveThirdsSurplusEligible
import all OddPerfect.FiveThirdsSurplusEligible
public import OddPerfect.FiveThirdsForkClosure
import all OddPerfect.FiveThirdsSurplusIndex
import all OddPerfect.FiveThirdsResidualRank
import all OddPerfect.FiveThirdsThreeHighClosure

/-!
# Index bounds from eligible ordinary square primes above 1000

BRANCH_MAP: ROOT. Closure argument: Exclude all candidates with fewer than
1,255 distinct prime divisors and all with k−2v≤570, including every exponent
E≤571, without a bound on the supplier.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

private theorem ordinary_eligible {N p x : ℕ} (c : FiveThirdsSupplierChain N p)
    (hx : x∈forkOrdinary N p) : x.Prime ∧ 1000<x ∧
      ∀ r : ℕ,r.Prime → 7≤r → r≤1000 → ¬r∣x^2+x+1 := by
  obtain ⟨xm,excluded⟩ := mem_sdiff.mp hx
  simp only [mem_insert,mem_singleton,not_or] at excluded
  have xp := Nat.prime_of_mem_primeFactors xm
  have xd := Nat.dvd_of_mem_primeFactors xm
  exact ⟨xp,c.ordinary_above_thousand x hx,fun r rp lo hi div => c.fork_no_prime_le_1000 rp lo hi
    (c.step x xd xp excluded.1 excluded.2.1 excluded.2.2 r rp lo div)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem numerical_prefixes :
    sieveIndexPrefix.card=1251 ∧ sieveIndexPrefix_short.card=1168 ∧
    (∀ q∈sieveIndexPrefix,1<q ∧ q≤51239) ∧
    1000*(∏ q∈sieveIndexPrefix,q)<1111*(∏ q∈sieveIndexPrefix,(q-1)) ∧
    600000*(∏ q∈sieveIndexPrefix_short,q)<665489*(∏ q∈sieveIndexPrefix_short,(q-1)) := by
  decide +kernel

private theorem cut_product {b P D : ℕ} (hb : 1<b) (hp : 0<D) (S T : Finset ℕ)
    (size : S.card≤T.card) (cut : ∀ x∈S,x≤b → x∈T) (rangeT : ∀ x∈T,1<x ∧ x≤b)
    (cert : D*(∏x∈T,x)<P*(∏x∈T,(x-1))) : (∏x∈S,primeAbundancyLimit x)<(P:ℚ)/D := by
  have ub := prod_primeAbundancyLimit_le_of_cut hb S T size (by
    intro x hx
    obtain ⟨xm,out⟩ := mem_sdiff.mp hx
    exact le_of_not_ge fun hi => out (cut x xm hi)) (fun x hx => rangeT x (mem_sdiff.mp hx).1)
  have dp : 0<∏x∈T,(x-1) := prod_pos (fun x hx => by have := (rangeT x hx).1; omega)
  have num : ((∏x∈T,x : ℕ):ℚ)/(∏x∈T,(x-1):ℕ)<(P:ℚ)/D := by
    rw [div_lt_div_iff₀ (by exact_mod_cast dp) (by exact_mod_cast hp)]
    exact_mod_cast (by simpa [Nat.mul_comm D] using cert : (∏x∈T,x)*D<P*(∏x∈T,(x-1)))
  apply ub.trans_lt
  simpa only [primeAbundancyLimit,prod_div_distrib,Nat.cast_prod] using num

private theorem short_product {N p : ℕ} (c : FiveThirdsSupplierChain N p)
    (S : Finset ℕ) (sub : S⊆forkOrdinary N p) (num : S.card≤1168) :
    (∏x∈S,primeAbundancyLimit x)<(665489/600000:ℚ) := by
  obtain ⟨_,short,bounds,_,cert⟩ := numerical_prefixes
  apply cut_product (b:=47699) (P:=665489) (D:=600000) (by decide) (by decide) S sieveIndexPrefix_short
    (num.trans short.ge) _ _ cert
  · intro x hx hi
    obtain ⟨xp,lo,safe⟩ := ordinary_eligible c (sub hx)
    exact mem_filter.mpr ⟨sieveIndexPrefix_mem xp lo (by omega) safe,hi⟩
  · intro x hx
    obtain ⟨xm,hi⟩ := mem_filter.mp hx
    exact ⟨(bounds x xm).1,hi⟩

/-- The lower bound on the ordinary index forces at least 1,252 ordinary
primes that pass the small-divisor sieve, in addition to 3, 5 and p. -/
theorem FiveThirdsSupplierChain.sieved_rank {N p : ℕ} (c : FiveThirdsSupplierChain N p) :
    1255≤N.primeFactors.card := by
  by_contra! small
  obtain ⟨full,_,bounds,cert,_⟩ := numerical_prefixes
  let S := forkOrdinary N p
  have hc : ({3,5,p}:Finset ℕ).card=3 := by
    have := c.supplier_gt_ten_thousand
    simp [show 3≠p by omega,show 5≠p by omega]
  have size : S.card≤sieveIndexPrefix.card := by
    change (N.primeFactors \ {3,5,p}).card≤_
    rw [card_sdiff_of_subset (head_subset c),hc,full]
    omega
  have upper := cut_product (b:=51239) (P:=1111) (D:=1000) (by decide) (by decide) S sieveIndexPrefix size
    (fun x hx hi => by
      obtain ⟨xp,lo,safe⟩ := ordinary_eligible c hx
      exact sieveIndexPrefix_mem xp lo hi safe) bounds cert
  exact (c.ordinary_index_gt.trans_le (prod_le_prod₀
    (fun x _ => zero_le_one.trans (one_le_componentAbundancy x 2))
    (fun x hx => comp_le_lim (ordinary_eligible c hx).1.one_lt))).not_gt upper

/-- A labeled cover with at most 1,168 exceptional squares cannot reach the
required ordinary index, with no cap on the number of labeled squares. -/
theorem FiveThirdsSupplierChain.sieved_surplus_index_ceiling {N p : ℕ} (c : FiveThirdsSupplierChain N p)
    (S : Finset ℕ) (sub : S⊆forkOrdinary N p) (num : S.card≤1168) (label : ℕ → Fin 6 × ℕ)
    (inj : Set.InjOn label (↑(forkOrdinary N p \ S) : Set ℕ))
    (den : ∀ x∈forkOrdinary N p \ S,surplusDenom (label x)≤x) :
    (∏x∈forkOrdinary N p,componentAbundancy x 2)<(1111/1000:ℚ) := by
  have small := short_product c S sub num
  have rest := tail_product (forkOrdinary N p \ S)
    (fun x hx => c.ordinary_above_thousand x (mem_sdiff.mp hx).1) label inj den
  have all : (∏x∈forkOrdinary N p,componentAbundancy x 2)≤∏x∈forkOrdinary N p,primeAbundancyLimit x :=
    prod_le_prod₀ (fun x _ => zero_le_one.trans (one_le_componentAbundancy x 2))
      (fun x hx => comp_le_lim (ordinary_eligible c hx).1.one_lt)
  apply all.trans_lt
  rw [←prod_sdiff (f:=primeAbundancyLimit) sub]
  calc
    _ ≤ (600/599:ℚ)*(∏x∈S,primeAbundancyLimit x) := mul_le_mul_of_nonneg_right rest
      (prod_nonneg fun x _ => div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg (x-1)))
    _ < (600/599:ℚ)*(665489/600000) := mul_lt_mul_of_pos_left small (by norm_num)
    _ = _ := by norm_num

end OddPerfect.FiveThirds
