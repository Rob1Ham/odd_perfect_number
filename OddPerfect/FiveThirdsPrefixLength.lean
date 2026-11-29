module

public import OddPerfect.FiveThirdsOrderBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Order counts for the residual prime support containing 29, 251 and 5231

BRANCH_MAP: ROOT (five-thirds).
Closure: Once the component length at a large base is divisible by 35, five
available order-seven targets and six available order-seven-or-25 targets
exclude every proper multiple of 35.
-/

public section

namespace OddPerfect.FiveThirds

open Finset

private theorem four_fiber_bound (S : Finset ℕ) (f : ℕ → ℕ) {a b c d : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (S.filter (f · = a)).card + (S.filter (f · = b)).card +
      (S.filter (f · = c)).card + (S.filter (f · = d)).card ≤ S.card := by
  classical
  have H := (sum_card_fiberwise_eq_card_filter S ({a,b,c,d} : Finset ℕ) f).le.trans
    (card_filter_le _ _)
  simpa [hab,hac,had,hbc,hbd,hcd,Nat.add_assoc] using H

private theorem prefix_support_caps {t u x y p : ℕ}
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p}) :
    ((t.primeFactors.erase p).filter (fun q => 7 ∣ q-1)).card ≤ 5 ∧
    ((t.primeFactors.erase p).filter (fun q => 7 ∣ q-1 ∨ 25 ∣ q-1)).card ≤ 6 := by
  have bound {v : ℕ} (hv : v ∈ t.primeFactors.erase p) :
      v = 131 ∨ v = 21491 ∨ v = 29 ∨ v = 251 ∨ v = 5231 ∨ v = u ∨ v = x ∨ v = y := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hv
    simpa [hsupp,hne] using hm
  have cap7 : (t.primeFactors.erase p).filter (fun q => 7 ∣ q-1) ⊆ {21491,29,u,x,y} := by
    intro v hv
    obtain ⟨hm,hd⟩ := mem_filter.mp hv
    rcases bound hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> norm_num at hd
  have cap725 : (t.primeFactors.erase p).filter (fun q => 7 ∣ q-1 ∨ 25 ∣ q-1) ⊆
      {21491,29,251,u,x,y} := by
    intro v hv
    obtain ⟨hm,hd⟩ := mem_filter.mp hv
    rcases bound hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> norm_num at hd
  have base : ({u,x,y} : Finset ℕ).card ≤ 3 := by
    have A := card_insert_le u {x,y}; have B := card_insert_le x {y}; simp only [card_singleton] at B; omega
  have A := card_insert_le 29 {u,x,y}
  have B := card_insert_le 21491 {29,u,x,y}
  have C := card_insert_le 251 {u,x,y}
  have D := card_insert_le 29 {251,u,x,y}
  have E := card_insert_le 21491 {29,251,u,x,y}
  exact ⟨(card_le_card cap7).trans (by omega), (card_le_card cap725).trans (by omega)⟩

private theorem two_in_fiber {S : Finset ℕ} {f : ℕ → ℕ} {d : ℕ}
    (h : ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧ f q = d ∧ f r = d) :
    2 ≤ (S.filter (f · = d)).card := by
  obtain ⟨q,hq,r,hr,hqr,hqo,hro⟩ := h
  exact one_lt_card.mpr ⟨q,mem_filter.mpr ⟨hq,hqo⟩,r,mem_filter.mpr ⟨hr,hro⟩,hqr⟩

private theorem one_in_fiber {S : Finset ℕ} {f : ℕ → ℕ} {d : ℕ}
    (h : ∃ q ∈ S, f q = d) : 1 ≤ (S.filter (f · = d)).card := by
  obtain ⟨q,hq,hqo⟩ := h
  exact card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,hqo⟩⟩

private theorem two_eligible {t p d : ℕ} (hd : 1 < d) (pred : ℕ → Prop) [DecidablePred pred]
    (accept : ∀ q, d ∣ q-1 → pred q)
    (h : ∃ q ∈ t.primeFactors.erase p, ∃ r ∈ t.primeFactors.erase p, q ≠ r ∧
      orderOf (p : ZMod q) = d ∧ orderOf (p : ZMod r) = d) :
    2 ≤ (((t.primeFactors.erase p).filter pred).filter (fun q => orderOf (p : ZMod q) = d)).card := by
  apply two_in_fiber
  obtain ⟨q,hq,r,hr,hqr,hqo,hro⟩ := h
  have keep {v : ℕ} (hv : v ∈ t.primeFactors.erase p) (ho : orderOf (p : ZMod v) = d) :
      v ∈ (t.primeFactors.erase p).filter pred := by
    have hvp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hv)
    let : Fact v.Prime := ⟨hvp⟩
    have hz : (p : ZMod v) ≠ 0 := by
      intro hz
      rw [hz,orderOf_zero] at ho
      omega
    exact mem_filter.mpr ⟨hv,accept v (ho ▸ ZMod.orderOf_dvd_card_sub_one hz)⟩
  exact ⟨q,keep hq hqo,r,keep hr hro,hqr,hqo,hro⟩

/-- Count exact orders. This implication also applies to larger supports when
those supports satisfy the same two bounds. -/
private theorem length_eq_of_counts {L : ℕ} (hpos : 0 < L) (h35 : 35 ∣ L)
    (S T : Finset ℕ) (f : ℕ → ℕ) (hS : S.card ≤ 5) (hT : T.card ≤ 6)
    (h7 : 2 ≤ (S.filter (f · = 7)).card) (h35' : 2 ≤ (S.filter (f · = 35)).card)
    (h7T : 2 ≤ (T.filter (f · = 7)).card) (h35T : 2 ≤ (T.filter (f · = 35)).card)
    (h25 : 25 ∣ L → 2 ≤ (T.filter (f · = 25)).card)
    (h175 : 175 ∣ L → 1 ≤ (T.filter (f · = 175)).card)
    (hextra : ∀ d, 7 ∣ d → d ∣ L → 1 ≤ (S.filter (f · = d)).card) : L = 35 := by
  obtain ⟨k,rfl⟩ := h35
  by_contra hne
  have hk : k ≠ 1 := by omega
  obtain ⟨l,hl,hdiv⟩ := Nat.exists_prime_and_dvd hk
  have hl2 := hl.two_le
  obtain ⟨m,hm⟩ := hdiv
  have big : 35*l ∣ 35*k := by rw [hm]; exact ⟨m,by ring⟩
  by_cases h5 : l = 5
  · subst l
    have h25' := h25 ((by decide : 25 ∣ 175).trans big)
    have h175' := h175 big
    have hb := four_fiber_bound T f (a:=7) (b:=35) (c:=25) (d:=175)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  · have hsmall : 7*l ∣ 35*l := ⟨5,by ring⟩
    have h1 := hextra (7*l) (dvd_mul_right 7 l) (hsmall.trans big)
    have h2 := hextra (35*l) ((by decide : 7 ∣ 35).trans (dvd_mul_right 35 l)) big
    have hb := four_fiber_bound S f (a:=7) (b:=35) (c:=7*l) (d:=35*l)
      (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

/-- At any large residual prime whose length is divisible by 35, the two
bounds on eligible primes force the exponent to be exactly 34. -/
theorem exponent_eq_34_of_order_caps {t p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q % 3 = 2)
    (hp : p ∈ t.primeFactors) (hbig : 1000000 ≤ p) (h35 : 35 ∣ t.factorization p + 1)
    (hS : ((t.primeFactors.erase p).filter (fun q => 7 ∣ q-1)).card ≤ 5)
    (hT : ((t.primeFactors.erase p).filter (fun q => 7 ∣ q-1 ∨ 25 ∣ q-1)).card ≤ 6) :
    t.factorization p = 34 := by
  let S := (t.primeFactors.erase p).filter (fun q => 7 ∣ q-1)
  let T := (t.primeFactors.erase p).filter (fun q => 7 ∣ q-1 ∨ 25 ∣ q-1)
  let f := fun q : ℕ => orderOf (p : ZMod q)
  have hodd : Odd (t.factorization p + 1) :=
    (Nat.isSquare_iff_even_factorization.mp hsq p (Nat.prime_of_mem_primeFactors hp)).add_one
  have two7 := residual_two_order_seven ht h hs hp ((by decide : 7 ∣ 35).trans h35)
  have two35 := residual_two_order_thirty_five ht h hs hp hbig h35
  have single {d : ℕ} (hd7 : 7 ∣ d) (hpos : 1 < d) (hd : d ∣ t.factorization p + 1) :=
    residual_order_of_odd_length ht h hp (by omega : 3 ≤ p) hpos (hodd.of_dvd_nat hd)
      (fun H => (by decide : ¬7 ∣ 12) (hd7.trans H))
      (fun H => (by decide : ¬7 ∣ 60) (hd7.trans H)) hd
  have hlen : t.factorization p + 1 = 35 := by
    apply length_eq_of_counts (by omega) h35 S T f hS hT
    · exact two_eligible (by decide) _ (fun _ hq => hq) two7
    · exact two_eligible (by decide) _ (fun _ hq => (by decide : 7 ∣ 35).trans hq) two35
    · exact two_eligible (by decide) _ (fun _ hq => Or.inl hq) two7
    · exact two_eligible (by decide) _ (fun _ hq => Or.inl ((by decide : 7 ∣ 35).trans hq)) two35
    · intro hl
      exact two_eligible (by decide) _ (fun _ hq => Or.inr hq) (residual_two_order_twenty_five ht h hs hp hl)
    · intro hl
      obtain ⟨q,hq,hord,hpred⟩ := single (by decide : 7 ∣ 175) (by decide) hl
      exact one_in_fiber ⟨q,mem_filter.mpr ⟨hq,Or.inl ((by decide : 7 ∣ 175).trans hpred)⟩,hord⟩
    · intro d hd7 hd
      have hpos : 1 < d := by
        by_cases hz : d = 0
        · simp [hz] at hd
        · have := Nat.le_of_dvd (by omega : 0 < d) hd7; omega
      obtain ⟨q,hq,hord,hpred⟩ := single hd7 hpos hd
      exact one_in_fiber ⟨q,mem_filter.mpr ⟨hq,hd7.trans hpred⟩,hord⟩
  omega

/-- For the recurring nine-prime support, a length divisible by 35 at `p`
forces exponent 34. The other three free primes have no size restrictions. -/
theorem prefix_exponent_eq_34_of_length {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q % 3 = 2)
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p})
    (hbig : 1000000 ≤ p) (h35 : 35 ∣ t.factorization p + 1) : t.factorization p = 34 := by
  have hp : p ∈ t.primeFactors := by simp [hsupp]
  obtain ⟨hS,hT⟩ := prefix_support_caps hsupp
  exact exponent_eq_34_of_order_caps ht hsq h hs hp hbig h35 hS hT

end OddPerfect.FiveThirds
