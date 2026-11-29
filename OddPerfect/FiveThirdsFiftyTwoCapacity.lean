module

public import OddPerfect.FiveThirdsFiftyTwo
public import OddPerfect.FiveThirdsSupplierBudget
import OddPerfect.Primitive
import Mathlib.FieldTheory.Finite.Basic

/-!
# An order-five supplier at exponents at least 52

BRANCH_MAP: A1.
Closure: Exclude every candidate with 61-exponent at least 52, at most five
outside primes and no high-valuation order-five supplier.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- The prime support remaining after removing 61 and the three outputs of its
component at exponent 52. -/
@[expose] def fiftyTwoOutside (v : ℕ) : Finset ℕ :=
  v.primeFactors.filter (fun p => p ∉ ({61,107,2333,largeLength53Factor} : Finset ℕ))

private theorem length_le_targets_61 {v p : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hp : p ∈ v.primeFactors) :
    (v.factorization p+1).factorization 61 ≤
      ((fiftyTwoOutside v).filter (fun q => 61 ∣ q-1)).card := by
  classical
  let targets := (fiftyTwoOutside v).filter (fun q => 61 ∣ q-1)
  let orders := targets.image (fun q => orderOf (p : ZMod q))
  have prime61 : Nat.Prime 61 := by decide
  have hprime := Nat.prime_of_mem_primeFactors hp
  have count : (range ((v.factorization p+1).factorization 61)).card ≤ orders.card := by
    apply card_le_card_of_injOn (fun i : ℕ => 61^(i+1))
    · intro i hi
      obtain ⟨q,hq,ho,hpred⟩ := exists_prime_order_prime_pow hprime.one_lt prime61 (by decide) i
      let : Fact q.Prime := ⟨hq⟩
      have hgt : 1 < (61:ℕ)^(i+1) := one_lt_pow₀ prime61.one_lt (Nat.succ_ne_zero i)
      have hne : (p : ZMod q) ≠ 1 := by intro eq; rw [eq, orderOf_one] at ho; omega
      have hd : q ∣ sigma 1 (p^v.factorization p) := by
        rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hprime hq, ite_eq_right hne, ho]
        exact (prime61.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr (mem_range.mp hi)
      have hout : q ∣ sigma 1 v := hd.trans (by
        rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hv.ne']
        exact dvd_prod_of_mem _ hp)
      have hmod := (dvd_pow_self 61 (Nat.succ_ne_zero i)).trans hpred
      have hbig := Nat.le_of_dvd (show 0<q-1 by have := hq.one_lt; omega) hmod
      have hnot65 : ¬q ∣ 65 := by
        intro H
        rcases hq.dvd_mul.mp (show q ∣ 5*13 from H) with h5 | h13
        · have := Nat.le_of_dvd (by decide : 0<5) h5; omega
        · have := Nat.le_of_dvd (by decide : 0<13) h13; omega
      have hqv := (hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hout 61)).resolve_left hnot65
      have outside : q ∈ fiftyTwoOutside v := by
        refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hqv,hv.ne'⟩, ?_⟩
        intro named
        simp only [mem_insert,mem_singleton] at named
        rcases named with rfl | rfl | rfl | rfl <;> exact (by decide : ¬61 ∣ _-1) hmod
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨outside,hmod⟩,ho⟩
    · intro i _ j _ eq
      exact Nat.succ.inj (Nat.pow_right_injective (by decide : 2≤61) eq)
  simpa [orders, targets] using count.trans card_image_le

private theorem total_weight_le (S C : Finset ℕ) (sub : C ⊆ S) (small : S.card ≤ 5)
    (w : ℕ → ℕ) (inC : ∀ p ∈ C, w p ≤ C.card)
    (outC : ∀ p ∈ S \ C, w p ≤ 10+C.card) : ∑ p ∈ S, w p ≤ 50 := by
  have left := sum_le_card_nsmul C w C.card inC
  have right := sum_le_card_nsmul (S \ C) w (10+C.card) outC
  rw [smul_eq_mul] at left right
  rw [card_sdiff_of_subset sub] at right
  have number : ∀ m j : Fin 6, j.val ≤ m.val →
      (m.val-j.val)*(10+j.val)+j.val*j.val ≤ 50 := by decide
  have size := card_le_card sub
  rw [← sum_sdiff sub (f := w)]
  exact (Nat.add_le_add right left).trans
    (number ⟨S.card,by omega⟩ ⟨C.card,by omega⟩ size)

/-- At every exponent, the directions from 61 and the three length-53 outputs
return zero copies of 61. The cofactor equation fixes the outside total. -/
theorem outside_sixty_one_supply {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61) :
    1 + ∑ p ∈ fiftyTwoOutside v, (sigma 1 (p^v.factorization p)).factorization 61 =
      v.factorization 61 := by
  have prime61 : Nat.Prime 61 := by decide
  have balance := congrArg (fun n : ℕ => n.factorization 61) h
  change (61 * sigma 1 v).factorization 61 = (65*v).factorization 61 at balance
  rw [Nat.factorization_mul prime61.ne_zero (sigma_pos 1 v hv.ne').ne',
    Nat.factorization_mul (by decide : (65:ℕ) ≠ 0) hv.ne', Finsupp.add_apply,
    Finsupp.add_apply, prime61.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬61 ∣ 65), zero_add] at balance
  rw [← balance]
  congr 1
  rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hv.ne']
  change _ = (∏ p ∈ v.primeFactors, sigma 1 (p^v.factorization p)).factorization 61
  rw [Nat.factorization_prod_apply (fun p hp => (sigma_pos 1 _
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'), fiftyTwoOutside, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases named : p ∈ ({61,107,2333,largeLength53Factor} : Finset ℕ)
  swap
  · simp [named]
  have cases : p=61 ∨ p=107 ∨ p=2333 ∨ p=largeLength53Factor := by
    simpa only [mem_insert, mem_singleton] using named
  have hnot : ¬61 ∣ sigma 1 (p^v.factorization p) := by
    rcases cases with rfl | other
    · rw [Nat.dvd_iff_mod_eq_zero, sigma_prime_pow_mod_self prime61]
      decide
    · exact (length_fifty_three_nonsuppliers hv h hs hp other).2.2
  simp [named, Nat.factorization_eq_zero_of_not_dvd hnot]

/-- Above exponent 51, at most five outside primes force a nontrivial fifth
root of unity modulo 61^11 at a base whose length is divisible by five. -/
theorem high_supplier_of_fifty_two_le {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61)
    (he : 52 ≤ v.factorization 61) (small : (fiftyTwoOutside v).card ≤ 5) :
    ∃ p ∈ fiftyTwoOutside v, ¬61 ∣ p-1 ∧ 5 ∣ v.factorization p+1 ∧ 61^11 ∣ p^5-1 := by
  let S := fiftyTwoOutside v
  let C := S.filter (fun p => 61 ∣ p-1)
  let w := fun p => (sigma 1 (p^v.factorization p)).factorization 61
  have supply : 1 + ∑ p ∈ S, w p = v.factorization 61 := outside_sixty_one_supply hv h hs
  have weight {p} (hp : p ∈ S) : w p = sixtyOneWeight p (v.factorization p+1) := by
    have hp' := (mem_filter.mp (show p ∈ fiftyTwoOutside v from hp)).1
    have hr := cofactor_exponents_mod_six hv h hs hp'
    have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ v.factorization p+1)
    have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ v.factorization p+1)
    exact sixty_one_component_weight (Nat.prime_of_mem_primeFactors hp') ((h2.mul_left h2).mul_left h3)
  by_contra none
  have cap := total_weight_le S C (filter_subset _ _) small w (by
    intro p hp
    obtain ⟨hpS,hmod⟩ := mem_filter.mp hp
    rw [weight hpS, sixtyOneWeight, ite_eq_left hmod]
    exact length_le_targets_61 hv h (mem_filter.mp hpS).1) (by
    intro p hp
    obtain ⟨hpS,hpC⟩ := mem_sdiff.mp hp
    have hne : ¬61 ∣ p-1 := fun m => hpC (mem_filter.mpr ⟨hpS,m⟩)
    rw [weight hpS, sixtyOneWeight, ite_eq_right hne]
    by_cases act : 5 ∣ v.factorization p+1 ∧ 61 ∣ p^5-1
    · rw [ite_eq_left act]
      have hnot : ¬61^11 ∣ p^5-1 := fun hd => none ⟨p,hpS,hne,act.1,hd⟩
      have hpv := (mem_filter.mp hpS).1
      have gt : 1 < p^5 := one_lt_pow₀ (Nat.prime_of_mem_primeFactors hpv).one_lt (by decide)
      rw [(by decide : Nat.Prime 61).pow_dvd_iff_le_factorization (by omega : p^5-1 ≠ 0)] at hnot
      exact Nat.add_le_add (by omega) (length_le_targets_61 hv h hpv)
    · simp [act])
  omega

/-- A multiple of 53 in the length of the 61-component is sufficient. -/
theorem length_fifty_three_high_supplier {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61)
    (he : 53 ∣ v.factorization 61+1) (small : (fiftyTwoOutside v).card ≤ 5) :
    ∃ p ∈ fiftyTwoOutside v, ¬61 ∣ p-1 ∧ 5 ∣ v.factorization p+1 ∧ 61^11 ∣ p^5-1 := by
  have lower := Nat.le_of_dvd (Nat.succ_pos _) he
  exact high_supplier_of_fifty_two_le hv h hs (by omega) small

/-- At exponent 52, 51 copies of 61 are required from the outside primes. -/
theorem fifty_two_high_supplier {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61)
    (he : v.factorization 61 = 52) (small : (fiftyTwoOutside v).card ≤ 5) :
    ∃ p ∈ fiftyTwoOutside v, ¬61 ∣ p-1 ∧ 5 ∣ v.factorization p+1 ∧ 61^11 ∣ p^5-1 :=
  high_supplier_of_fifty_two_le hv h hs he.ge small

end OddPerfect.FiveThirds
