module

public import OddPerfect.FiveThirdsPrefixLength
public import OddPerfect.FiveThirdsPrefixFloors
public import OddPerfect.FiveThirdsPrefixSupply
public import OddPerfect.FiveThirdsPrefixValuations
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import OddPerfect.FiveThirdsJointSupply

/-!
# Exponent at the large prime for the recurring five-thirds support

BRANCH_MAP: ROOT (five-thirds).
Closure: For the specified size intervals, the other components cannot meet the
valuation demands at 29 and 251. The resulting length multiple and exact-order
count exclude all exponents other than 34 at the remaining base.
-/

public section

namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

private theorem length_weight_le {t z q : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hz : z ∈ t.primeFactors) (hz3 : 3 ≤ z) (hq : q = 29 ∨ q = 251) :
    (t.factorization z + 1).factorization q ≤ (t.primeFactors.filter (fun r => r%q=1)).card := by
  classical
  have hpr : q.Prime := by rcases hq with rfl|rfl <;> norm_num
  have ho : Odd q := by rcases hq with rfl|rfl <;> decide
  have h12 : ¬q ∣ 12 := by rcases hq with rfl|rfl <;> decide
  have h60 : ¬q ∣ 60 := by rcases hq with rfl|rfl <;> decide
  let T := t.primeFactors.filter (fun r => r%q=1)
  have bound : (range ((t.factorization z+1).factorization q)).card ≤
      (T.image (fun r => orderOf (z : ZMod r))).card := by
    apply card_le_card_of_injOn (fun i : ℕ => q^(i+1))
    · intro i hi
      have hd := (hpr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr (mem_range.mp hi)
      have hf := dvd_pow_self q (Nat.succ_ne_zero i)
      obtain ⟨r,hr,hord,hpred⟩ := residual_order_of_odd_length ht h hz hz3
        (one_lt_pow₀ hpr.one_lt (Nat.succ_ne_zero i)) ho.pow (fun hh => h12 (hf.trans hh))
        (fun hh => h60 (hf.trans hh)) hd
      have hrpos := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr)).one_lt
      have hcon := (Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mpr (hf.trans hpred)
      have hval : r%q=1 := Eq.trans hcon.symm (Nat.mod_eq_of_lt hpr.one_lt)
      exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_of_mem_erase hr,hval⟩,hord⟩
    · intro i _ j _ hij
      exact Nat.succ.inj (Nat.pow_right_injective hpr.two_le hij)
  simpa [T] using bound.trans card_image_le

private theorem filter_insert_bound (a q : ℕ) (S : Finset ℕ) :
    ((insert a S).filter (fun r => r%q=1)).card ≤
      (if a%q=1 then 1 else 0) + (S.filter (fun r => r%q=1)).card := by
  by_cases ha : a%q=1
  · simpa [Finset.filter_insert,ha,Nat.add_comm] using card_insert_le a (S.filter (fun r => r%q=1))
  · simp [Finset.filter_insert,ha]

private theorem prefix_length_weight_le {t z u x y p q : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hz : z ∈ t.primeFactors) (hz3 : 3 ≤ z) (hq : q = 29 ∨ q = 251)
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p}) :
    (t.factorization z + 1).factorization q ≤
      (if u%q=1 then 1 else 0) + (if x%q=1 then 1 else 0) + (if y%q=1 then 1 else 0) + 1 := by
  have hh : t.primeFactors.filter (fun r => r%q=1) = ({u,x,y,p} : Finset ℕ).filter (fun r => r%q=1) := by
    rw [hsupp]
    rcases hq with rfl|rfl <;> norm_num [Finset.filter_insert]
  have hl := length_weight_le ht h hz hz3 hq
  rw [hh] at hl
  have A := filter_insert_bound u q {x,y,p}
  have B := filter_insert_bound x q {y,p}
  have C := filter_insert_bound y q {p}
  have D := (card_filter_le ({p} : Finset ℕ) (fun r => r%q=1))
  simp only [card_singleton] at D
  omega

private theorem sum_four_le (u x y p : ℕ) (w : ℕ → ℕ) :
    ∑ r ∈ ({u,x,y,p} : Finset ℕ), w r ≤ w u+w x+w y+w p := by
  have step (a : ℕ) (s : Finset ℕ) : ∑ r ∈ insert a s, w r ≤ w a + ∑ r ∈ s, w r := by
    by_cases ha : a ∈ s
    · simp [insert_eq_of_mem ha]
    · simp [ha]
  have A := step u {x,y,p}; have B := step x {y,p}; have C := step y {p}
  simp only [sum_singleton] at C
  omega

private theorem three_competitor_bound {t u x y p q a U X Y : ℕ} (ht : t ≠ 0)
    (hsq : IsSquare t) (h : ResidualBalance t)
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p}) (hq : q = 29 ∨ q = 251)
    (ha : 2*a=q-1) (hu : 3 ≤ u) (hx : 3 ≤ x) (hy : 3 ≤ y)
    (bu : (u^a-1).factorization q ≤ U) (bx : (x^a-1).factorization q ≤ X)
    (by' : (y^a-1).factorization q ≤ Y) (hxw : 3 ≤ X) (hyw : 3 ≤ Y) :
    t.factorization q ≤ max 3 U + X + Y + 3 + (sigma 1 (p^t.factorization p)).factorization q := by
  let w := fun r : ℕ => (sigma 1 (r^t.factorization r)).factorization q
  let J := (if u%q=1 then 1 else 0) + (if x%q=1 then 1 else 0) + (if y%q=1 then 1 else 0) + 1
  have hprime : q.Prime := by rcases hq with rfl|rfl <;> norm_num
  have hodd : Odd q := by rcases hq with rfl|rfl <;> decide
  have one {z b : ℕ} (hz : z ∈ t.primeFactors) (hz3 : 3 ≤ z) (hb : (z^a-1).factorization q ≤ b) :
      w z ≤ (if z%q=1 then 0 else b) + J := by
    have hzp := Nat.prime_of_mem_primeFactors hz
    have hw := prefix_component_weight_le hzp hprime hodd ha (Nat.isSquare_iff_even_factorization.mp hsq z hzp)
    have hl := prefix_length_weight_le ht h hz hz3 hq hsupp
    dsimp only [w,J]
    by_cases hn : z%q=1 <;> simp only [hn,ite_true,ite_false] at hw ⊢ <;> omega
  have A := one (by simp [hsupp] : u ∈ t.primeFactors) hu bu
  have B := one (by simp [hsupp] : x ∈ t.primeFactors) hx bx
  have C := one (by simp [hsupp] : y ∈ t.primeFactors) hy by'
  have H := sum_four_le u x y p w
  rw [show ∑ r ∈ ({u,x,y,p} : Finset ℕ), w r = t.factorization q from
    residual_free_prefix_budget ht hsq h hsupp hq] at H
  change t.factorization q ≤ max 3 U + X + Y + 3 + w p
  dsimp only [J] at A B C
  clear one
  by_cases hub : u%q=1 <;> by_cases hxb : x%q=1 <;> by_cases hyb : y%q=1 <;>
    simp only [hub,hxb,hyb,ite_true,ite_false] at A B C <;> omega

/-- In this range the large component must contribute at least 11 copies of
29 and 3 copies of 251 to the divisor sum. -/
theorem prefix_large_component_supply {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q % 3 = 2)
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p})
    (hu : 5794131 ≤ u) (hu' : u ≤ 5806242) (hx : 1386660 ≤ x) (hx' : x < 25000000000)
    (hy : 1386660 ≤ y) (hy' : y < 20000000000000000000000000000000) (hp : 1386660 ≤ p) :
    11 ≤ (sigma 1 (p^t.factorization p)).factorization 29 ∧
    3 ≤ (sigma 1 (p^t.factorization p)).factorization 251 := by
  have small (q : ℕ) (hq : q ∈ t.primeFactors) (hq' : q < 1386660) :
      q ∈ ({131,21491,29,251,5231} : Finset ℕ) := by
    rw [hsupp] at hq
    simp only [mem_insert,mem_singleton] at hq ⊢
    omega
  obtain ⟨d29,d251⟩ := prefix_fixed_exponent_floors ht hsq h hs small (by simp [hsupp]) (by simp [hsupp])
  have mod6 {z : ℕ} (hz : z ∈ t.primeFactors) (hz3 : 3 ≤ z) : z % 6 = 5 := by
    have hh := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hz).odd_of_ne_two (by omega))
    have h3 := hs z hz
    omega
  have um : u ∈ t.primeFactors := by simp [hsupp]
  have h6u := mod6 um (by omega)
  have h6x := mod6 (by simp [hsupp] : x ∈ t.primeFactors) (by omega)
  have h6y := mod6 (by simp [hsupp] : y ∈ t.primeFactors) (by omega)
  have A := three_competitor_bound ht hsq h hsupp (Or.inl rfl) (by decide : 2*14=29-1)
    (by omega) (by omega) (by omega) (prefix_u_valuation_29 hu hu' h6u)
    (prefix_x_valuation_29 (by omega) hx' h6x) (prefix_y_valuation_29 (by omega) hy' h6y) (by decide) (by decide)
  have B := three_competitor_bound ht hsq h hsupp (Or.inr rfl) (by decide : 2*125=251-1)
    (by omega) (by omega) (by omega) (prefix_u_valuation_251 (Nat.prime_of_mem_primeFactors um) hu hu' h6u)
    (prefix_x_valuation_251 (by omega) hx' h6x) (prefix_y_valuation_251 (by omega) hy' h6y) (by decide) (by decide)
  omega

/-- The exponent at `p` in this recurring five-thirds family is exactly 34.
All valuation bounds, order implications and prime certificates are proved
inside this theorem's dependencies. The stated size and support assumptions
are the entry conditions for this result. -/
theorem prefix_large_exponent_eq_34 {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q % 3 = 2)
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p})
    (hu : 5794131 ≤ u) (hu' : u ≤ 5806242) (hx : 1386660 ≤ x) (hx' : x < 25000000000)
    (hy : 1386660 ≤ y) (hy' : y < 20000000000000000000000000000000) (hp : 1386660 ≤ p) :
    t.factorization p = 34 := by
  obtain ⟨h29,h251⟩ := prefix_large_component_supply ht hsq h hs hsupp hu hu' hx hx' hy hy' hp
  have hl := prefix_length_dvd_of_double_supply ht hsq h (by simp [hsupp]) (by omega) hsupp
    (by omega) (by omega)
  exact prefix_exponent_eq_34_of_length ht hsq h hs hsupp (by omega) hl

/-- An exponent-34 component cannot supply the required factor of 13. -/
theorem not_thirteen_dvd_sigma_of_exponent_34 {t p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q % 3 = 2)
    (hp : p ∈ t.primeFactors) (he : t.factorization p = 34) : ¬13 ∣ sigma 1 (p^t.factorization p) := by
  intro hdiv
  have hl := ((residual_supplier_lengths ht hsq h hs hp).1 hdiv).2
  rw [he] at hl
  exact (by decide : ¬13 ∣ 34+1) hl

end OddPerfect.FiveThirds
