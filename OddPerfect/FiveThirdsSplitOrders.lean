module

public import OddPerfect.FiveThirdsPeriodicRepunits
public import OddPerfect.FiveThirdsFixedRank
import all OddPerfect.FiveThirdsFixedRank
import all OddPerfect.FiveThirdsThreeAdicSupport
import all OddPerfect.FiveThirdsSixtyOneFourLarge
import OddPerfect.Valuations

/-!
# Ordinary split squares forced by the supplier length

BRANCH_MAP: ROOT. Eliminate every two-high candidate with fewer than seventy
ordinary split-square bases, and bound the previously free exponent at three
linearly in the number of those bases.

Each divisor of the supplier length divisible by three requires its own
ordinary split target. Both a power of three and five times that power are
such divisors. The exact incoming valuation at three counts each split square
once, with one additional factor from five.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- Every length divisor divisible by 3 has its own ordinary split target. -/
theorem FiveThirdsSupplierChain.supplier_three_orders_le_split {N p : ℕ} (c : FiveThirdsSupplierChain N p) :
    (((N.factorization p+1).divisors.filter fun i => 3∣i).card)≤(ordinarySplitSquares N p).card := by
  classical
  let T := ordinarySplitSquares N p
  have cover : ((N.factorization p+1).divisors.filter fun i => 3∣i)⊆
      T.image (fun r : ℕ => orderOf (p:ZMod r)) := by
    intro i hi
    obtain ⟨di,h3⟩ := mem_filter.mp hi
    have pos := Nat.pos_of_mem_divisors di
    have gtOne : 1 < i := (by decide : 1<3).trans_le (Nat.le_of_dvd pos h3)
    obtain ⟨r,rm,ord,pred⟩ := exists_forced_order_of_length c.perfect c.odd
      c.pPrime rfl gtOne (Nat.dvd_of_mem_divisors di)
    obtain ⟨ne,mem⟩ := mem_erase.mp rm
    have gt := (Nat.prime_of_mem_primeFactors mem).one_lt
    have ret := h3.trans pred
    have split : r%3=1 := by omega
    apply mem_image.mpr
    exact ⟨r,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem,by simp only [mem_insert,mem_singleton]; omega⟩,split⟩,ord⟩
  exact (card_le_card cover).trans card_image_le

private theorem twice_three_valuation_le_orders {L : ℕ} (hL : 0<L) (h5 : 5∣L) :
    2*L.factorization 3≤(L.divisors.filter fun i => 3∣i).card := by
  let v := L.factorization 3
  let powers := (range v).image fun i => (3:ℕ)^(i+1)
  let mixed := powers.image fun t => 5*t
  have count : powers.card=v := by
    dsimp only [powers]
    rw [card_image_of_injective]
    · exact card_range _
    · exact fun i j eq => Nat.succ.inj (Nat.pow_right_injective (by decide : 2≤3) eq)
  have count' : mixed.card=v := by
    dsimp only [mixed]
    rw [card_image_of_injective _ (fun i j eq => by change 5*i=5*j at eq; omega),count]
  have single (i : ℕ) (hi : i∈range v) : 3^(i+1)∣L :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hL.ne').mpr (mem_range.mp hi)
  have cop (i : ℕ) : Nat.Coprime 5 (3^(i+1)) := (by decide : Nat.Coprime 5 3).pow_right _
  have disj : Disjoint powers mixed := by
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨b,_,eq⟩ := mem_image.mp ht'
    have dvd : 5∣3^(i+1) := eq ▸ dvd_mul_right 5 b
    exact (by decide : ¬5∣3) ((by decide : Nat.Prime 5).dvd_of_dvd_pow dvd)
  have cover : powers∪mixed⊆L.divisors.filter fun i => 3∣i := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨single i hi,hL.ne'⟩,dvd_pow_self _ (Nat.succ_ne_zero i)⟩
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(cop i).mul_dvd_of_dvd_of_dvd h5 (single i hi),hL.ne'⟩,
        dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero i)) _⟩
  have cap := card_le_card cover
  rw [card_union_of_disjoint disj,count,count'] at cap
  omega

/-- Each factor of 3 in the supplier length forces two distinct split
square targets through the orders 3^i and 5·3^i. -/
theorem FiveThirdsSupplierChain.twice_supplier_three_valuation_le_split {N p : ℕ}
    (c : FiveThirdsSupplierChain N p) :
    2*(N.factorization p+1).factorization 3≤(ordinarySplitSquares N p).card :=
  (twice_three_valuation_le_orders (Nat.succ_pos _) c.pLen).trans c.supplier_three_orders_le_split

/-- The component at five supplies one factor of 3, each ordinary split
square supplies one, and the supplier contributes the valuation of its length. -/
theorem FiveThirdsSupplierChain.three_exponent_split_identity {N p : ℕ}
    (c : FiveThirdsSupplierChain N p) :
    N.factorization 3=1+(ordinarySplitSquares N p).card+(N.factorization p+1).factorization 3 := by
  let T := ordinarySplitSquares N p
  let w (q : ℕ) := (sigma 1 (q^N.factorization q)).factorization 3
  have m5 : 5∈N.primeFactors := Finsupp.mem_support_iff.mpr (show N.factorization 5≠0 by rw [c.five]; decide)
  have mp : p∈N.primeFactors :=
    Finsupp.mem_support_iff.mpr (show N.factorization p≠0 by have := c.pLen; omega)
  have p15 := c.p15
  have p5 : p≠5 := by omega
  have ntp : p∉T := by
    intro h
    have out := (mem_sdiff.mp (mem_filter.mp h).1).2
    simp at out
  have nt5 : 5∉T := fun h => (by decide : ¬5%3=1) (mem_filter.mp h).2
  have w5 : w 5=1 := by
    dsimp only [w]
    rw [c.five,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    change (2*3:ℕ).factorization 3=1
    rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_lt (by decide : 2<3),Nat.prime_three.factorization_self]
  have wp : w p=(N.factorization p+1).factorization 3 :=
    sigma_factorization_of_dvd_pred Nat.prime_three (by decide) c.pPrime (by have := c.pPrime.one_lt; omega)
  have ws (q : ℕ) (hq : q∈T) : w q=1 := by
    obtain ⟨mem,mod⟩ := mem_filter.mp hq
    obtain ⟨qp,_,_,_,_,_,sq⟩ := ordinary_facts c mem
    dsimp [w]
    rw [sq,sigma_factorization_of_dvd_pred Nat.prime_three (by decide) qp (by have := qp.one_lt; omega)]
    exact Nat.prime_three.factorization_self
  have sub : insert 5 (insert p T)⊆N.primeFactors :=
    insert_subset m5 (insert_subset mp (fun q hq => (mem_sdiff.mp (mem_filter.mp hq).1).1))
  have total : (∑q∈insert 5 (insert p T),w q)=∑q∈N.primeFactors,w q := by
    apply sum_subset sub
    intro q qm out
    simp only [mem_insert,not_or] at out
    have notSplit : q%3≠1 := by
      intro mod
      apply out.2.2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨qm,by simp only [mem_insert,mem_singleton]; omega⟩,mod⟩
    exact nonsource (Nat.prime_of_mem_primeFactors qm) (even_away_five c.odd c.perfect c.five out.1) notSplit
  have run := factorization_eq_sum_sigma_factorizations c.perfect (by decide : Odd 3) Nat.prime_three
  change N.factorization 3=∑q∈N.primeFactors,w q at run
  rw [←total,sum_insert (by simp [nt5,Ne.symm p5]),sum_insert ntp,w5,wp,
    sum_congr rfl ws,sum_const,nsmul_eq_mul,mul_one] at run
  change N.factorization 3=1+((N.factorization p+1).factorization 3+T.card) at run
  change N.factorization 3=1+T.card+_
  omega

/-- The two-high branch needs at least seventy ordinary split squares.
Their number also gives a linear upper bound on the exponent at 3. -/
theorem FiveThirdsSupplierChain.split_order_bounds {N p : ℕ} (c : FiveThirdsSupplierChain N p) :
    70≤(ordinarySplitSquares N p).card ∧ N.factorization 3≤1+3*(ordinarySplitSquares N p).card/2 := by
  have cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2 := by
    rw [c.highs]
    exact (card_insert_le _ _).trans (by simp)
  have minE := five_thirds_three_exponent_ge_106 c.odd c.perfect c.five cap
  have count := c.twice_supplier_three_valuation_le_split
  have eq := c.three_exponent_split_identity
  omega

/-- Finite candidate list covering every exponent and supplier at a fixed
upper bound on the number of ordinary split squares. -/
@[expose] def boundedSplitCandidates (K : ℕ) : Finset ℕ :=
  (range (2+3*K/2)).biUnion fixedThreeCandidates

theorem FiveThirdsSupplierChain.mem_boundedSplitCandidates {N p K : ℕ} (c : FiveThirdsSupplierChain N p)
    (bound : (ordinarySplitSquares N p).card≤K) : N∈boundedSplitCandidates K := by
  apply mem_biUnion.mpr
  refine ⟨N.factorization 3,mem_range.mpr (by have := c.split_order_bounds.2; omega),
    mem_fixedThreeCandidates_iff.mpr ⟨c.odd,c.perfect,c.five,rfl,?_⟩⟩
  rw [c.highs]
  exact (card_insert_le _ _).trans (by simp)

/-- Finite test for the existence of a candidate with at most K ordinary
split squares. The supplier is selected among the actual prime factors. -/
@[expose] def boundedSplitExists (K : ℕ) : Bool :=
  decide (((boundedSplitCandidates K).filter fun N =>
    (N.primeFactors.filter fun p => p≠3 ∧ 4≤N.factorization p ∧ (ordinarySplitSquares N p).card≤K).Nonempty).Nonempty)

theorem boundedSplitExists_iff (K : ℕ) : boundedSplitExists K=true ↔
    ∃ N p : ℕ, FiveThirdsSupplierChain N p ∧ (ordinarySplitSquares N p).card≤K := by
  rw [boundedSplitExists,decide_eq_true_iff]
  constructor
  · rintro ⟨N,mem⟩
    obtain ⟨cover,⟨p,pm⟩⟩ := mem_filter.mp mem
    obtain ⟨memP,p3,high,bound⟩ := mem_filter.mp pm
    obtain ⟨E,_,hm⟩ := mem_biUnion.mp cover
    obtain ⟨ho,hN,h5,_,cap⟩ := mem_fixedThreeCandidates_iff.mp hm
    obtain ⟨q,c⟩ := exists_five_thirds_supplier_chain ho hN h5 cap
    have hit : p∈N.primeFactors.filter (fun r => 4≤N.factorization r) := mem_filter.mpr ⟨memP,high⟩
    rw [c.highs] at hit
    have eq : p=q := by simpa [p3] using hit
    exact ⟨N,q,c,eq ▸ bound⟩
  · rintro ⟨N,p,c,bound⟩
    have hit : p∈N.primeFactors.filter (fun r => 4≤N.factorization r) := c.highs ▸ (by simp)
    obtain ⟨pm,high⟩ := mem_filter.mp hit
    have p3 : p≠3 := by have := c.p15; omega
    exact ⟨N,mem_filter.mpr ⟨c.mem_boundedSplitCandidates bound,p,mem_filter.mpr ⟨pm,p3,high,bound⟩⟩⟩

/-- The exact bounded-split decision is false for every cutoff below 70. -/
theorem boundedSplitExists_eq_false_of_lt_seventy {K : ℕ} (hK : K<70) : boundedSplitExists K=false := by
  apply Bool.eq_false_iff.mpr
  intro test
  obtain ⟨_,_,c,bound⟩ := (boundedSplitExists_iff K).mp test
  exact (not_le_of_gt hK) (c.split_order_bounds.1.trans bound)

end OddPerfect.FiveThirds
