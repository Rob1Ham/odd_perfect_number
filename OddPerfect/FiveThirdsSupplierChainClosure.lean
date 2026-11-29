module

public import OddPerfect.FiveThirdsSupplierChainShape
public import OddPerfect.FiveThirdsSupplierChains

/-!
# The remaining supplier after excluding the finite fifth-block chains

Exclude actual five-thirds candidates with at most two fourth powers when
either 13 or 61 divides them, or when the supplier's fifth block forces a
forbidden square-prime chain.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

/-- The finite prime-divisor chain certificate excludes every supplier up to 10000. -/
theorem FiveThirdsSupplierChain.supplier_gt_ten_thousand {N p : ℕ} (s : FiveThirdsSupplierChain N p) :
    10000<p := by
  by_contra! small
  exact supplier_chain_impossible s.pPrime s.p15 small (fun q => q∣N) s.no7 s.no11 s.start s.step

/-- The full two-high family has no factor 7, 11, 13 or 61 and the length at 3
is coprime to 15. Its other high prime exceeds 10000 and supplies 5. -/
theorem five_thirds_two_high_after_supplier_chains {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) :
    4≤N.factorization 3 ∧ ¬7∣N ∧ ¬11∣N ∧ ¬13∣N ∧ ¬61∣N ∧
    ¬3∣N.factorization 3+1 ∧ ¬5∣N.factorization 3+1 ∧
    ∃ p∈N.primeFactors, 10000<p ∧ p%15=1 ∧ 5∣N.factorization p+1 ∧
      (ordCompl[3] (N.factorization p+1))%3=2 ∧
      (N.primeFactors.filter fun q => 4≤N.factorization q)={3,p} := by
  obtain ⟨v3,n11,l5,p,pm,p15,plen,unit,highs⟩ := five_thirds_two_high_remaining ho hN h5 cap
  obtain ⟨_,chain⟩ := exists_five_thirds_supplier_chain ho hN h5 cap
  let s : FiveThirdsSupplierChain N p :=
    ⟨ho,hN,h5,v3,chain.no7,n11,Nat.prime_of_mem_primeFactors pm,p15,plen,highs⟩
  obtain ⟨n13,n61⟩ := s.no_thirteen_sixty_one
  exact ⟨v3,s.no7,n11,n13,n61,s.three_not_dvd_three_length,l5,p,pm,s.supplier_gt_ten_thousand,
    p15,plen,unit,highs⟩

end OddPerfect.FiveThirds
