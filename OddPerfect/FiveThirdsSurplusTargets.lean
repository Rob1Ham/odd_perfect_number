module

public import OddPerfect.FiveThirdsSplitOrders
import all OddPerfect.FiveThirdsFixedRank
import OddPerfect.Valuations

/-!
# Selected order targets and their remaining capacity

BRANCH_MAP: ROOT. Exclude the whole family k−2v≤63 at arbitrary v and E by
bounding the ordinary abundancy from the sizes of its forced recipients and
pure powers. A selected target receives one factor from the high supplier,
so at most one ordinary square can send it a further factor.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

@[expose] def surplusKeys (v : ℕ) : Finset (Bool×ℕ) := univ ×ˢ Icc 1 v

@[expose] def surplusOrder (u : Bool×ℕ) : ℕ := (if u.1 then 5 else 1)*3^u.2

theorem surplusKeys_card (v : ℕ) : (surplusKeys v).card=2*v := by
  simp [surplusKeys,Nat.card_Icc]

private theorem surplusOrder_injective : Function.Injective surplusOrder := by
  have nomix (i j : ℕ) : 3^i≠5*3^j := by
    intro eq
    have hd : 5∣3^i := eq ▸ dvd_mul_right _ _
    exact (by decide : ¬5∣3) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  cases a <;> cases b <;> simp [surplusOrder] at eq ⊢
  · exact eq
  · exact nomix _ _ eq
  · exact nomix _ _ eq.symm
  · exact eq

/-- A chosen target for each of the two orders at every three-power level. -/
structure SurplusTargets (N p : ℕ) where
  target : Bool×ℕ → ℕ
  mem : ∀ u∈surplusKeys ((N.factorization p+1).factorization 3), target u∈ordinarySplitSquares N p
  injective : Set.InjOn target (↑(surplusKeys ((N.factorization p+1).factorization 3)) : Set (Bool×ℕ))
  pred : ∀ u∈surplusKeys ((N.factorization p+1).factorization 3), surplusOrder u∣target u-1
  supplied : ∀ u∈surplusKeys ((N.factorization p+1).factorization 3), target u∣sigma 1 (p^N.factorization p)

theorem FiveThirdsSupplierChain.exists_surplus_targets {N p : ℕ} (c : FiveThirdsSupplierChain N p) :
    Nonempty (SurplusTargets N p) := by
  classical
  let K := surplusKeys ((N.factorization p+1).factorization 3)
  have row (u : Bool×ℕ) (hu : u∈K) : ∃ r∈ordinarySplitSquares N p,
      orderOf (p:ZMod r)=surplusOrder u ∧ surplusOrder u∣r-1 ∧ r∣sigma 1 (p^N.factorization p) := by
    have bounds := mem_Icc.mp (mem_product.mp hu).2
    have powD := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr bounds.2
    have d3 : 3∣3^u.2 := dvd_pow_self _ (by omega)
    have ord3 : 3∣surplusOrder u := dvd_mul_of_dvd_right d3 _
    have pos : 0<surplusOrder u := by cases u with | mk b i => cases b <;> simp [surplusOrder]
    have gt := lt_of_lt_of_le (by decide : 1<3) (Nat.le_of_dvd pos ord3)
    have ordD : surplusOrder u∣N.factorization p+1 := by
      cases u with
      | mk b i =>
        cases b
        · simpa [surplusOrder] using powD
        · exact ((by decide : Nat.Coprime 5 3).pow_right i).mul_dvd_of_dvd_of_dvd c.pLen powD
    obtain ⟨r,rm,ord,pred⟩ := exists_forced_order_of_length c.perfect c.odd c.pPrime rfl gt ordD
    obtain ⟨ne,mem⟩ := mem_erase.mp rm
    have rp := Nat.prime_of_mem_primeFactors mem
    have gtR := rp.one_lt
    have rd := ord3.trans pred
    have sp : r%3=1 := by omega
    refine ⟨r,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem,by simp only [mem_insert,mem_singleton]; omega⟩,sp⟩,ord,pred,?_⟩
    let _ : Fact r.Prime := ⟨rp⟩
    have nonone : (p:ZMod r)≠1 := by intro one; rw [one,orderOf_one] at ord; omega
    rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff c.pPrime rp,ite_eq_right nonone,ord]
    exact ordD
  choose! f mem order pred supplied using row
  refine ⟨⟨f,mem,?_,pred,supplied⟩⟩
  intro u hu v hv eq
  apply surplusOrder_injective
  rw [←order u hu,←order v hv,eq]

/-- The ordinary sources assigned to any subset of split targets number at
most twice the cardinality of that subset. -/
theorem FiveThirdsSupplierChain.square_sources_le_twice {N p : ℕ} (c : FiveThirdsSupplierChain N p)
    (S U : Finset ℕ) (subS : S⊆forkOrdinary N p) (subU : U⊆ordinarySplitSquares N p)
    (has : ∀x∈S, ∃r∈U, r∣x^2+x+1) : S.card≤2*U.card := by
  classical
  choose! f mem div using has
  apply card_le_mul_card_image_of_maps_to mem
  intro r hr
  let V := S.filter fun x => f x=r
  obtain ⟨rp,_,_,_,_,lo,sq⟩ := ordinary_facts c (mem_filter.mp (subU hr)).1
  have bound := card_le_factorization_of_sigma_sources c.perfect (rp.odd_of_ne_two (by omega)) rp
    V (fun x hx => (mem_sdiff.mp (subS (mem_filter.mp hx).1)).1) (by
      intro x hx
      obtain ⟨m,eq⟩ := mem_filter.mp hx
      obtain ⟨xp,_,_,_,_,_,xs⟩ := ordinary_facts c (subS m)
      rw [xs,sigma_one_apply_prime_pow xp,←eq]
      simpa [sum_range_succ,add_comm,add_assoc,add_left_comm] using div x m)
  rwa [sq] at bound

/-- Two ordinary squares hitting the same selected target must be the same
source, since the supplier already hits that target. -/
theorem FiveThirdsSupplierChain.surplus_source_unique {N p x y : ℕ} (c : FiveThirdsSupplierChain N p)
    (D : SurplusTargets N p) (u : Bool×ℕ) (hu : u∈surplusKeys ((N.factorization p+1).factorization 3))
    (hx : x∈forkOrdinary N p) (hy : y∈forkOrdinary N p)
    (xd : D.target u∣x^2+x+1) (yd : D.target u∣y^2+y+1) : x=y := by
  by_contra ne
  obtain ⟨rp,_,_,_,_,lo,sq⟩ := ordinary_facts c (mem_filter.mp (D.mem u hu)).1
  obtain ⟨xp,_,_,_,xpne,_,xs⟩ := ordinary_facts c hx
  obtain ⟨yp,_,_,_,ypne,_,ys⟩ := ordinary_facts c hy
  have pm : p∈N.primeFactors :=
    Finsupp.mem_support_iff.mpr (show N.factorization p≠0 by have := c.pLen; omega)
  have bound := card_le_factorization_of_sigma_sources c.perfect (rp.odd_of_ne_two (by omega)) rp
    ({x,y,p}:Finset ℕ) (insert_subset (mem_sdiff.mp hx).1 (insert_subset (mem_sdiff.mp hy).1 (singleton_subset_iff.mpr pm))) (by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl
      · rw [xs,sigma_one_apply_prime_pow xp]
        simpa [sum_range_succ,add_left_comm,add_assoc,add_comm] using xd
      · rw [ys,sigma_one_apply_prime_pow yp]
        simpa [sum_range_succ,add_left_comm,add_assoc,add_comm] using yd
      · exact D.supplied u hu)
  rw [sq] at bound
  simp [ne,xpne,ypne] at bound

end OddPerfect.FiveThirds
