module

public import OddPerfect.FiveThirdsLengths
public import OddPerfect.CyclotomicOrders
import Mathlib.FieldTheory.Finite.Basic

/-!
# Orders forced by one component supplying both 13 and 61

BRANCH_MAP: A1.
Closure: Fewer than three residual primes congruent to 14 modulo 39 excludes
joint supply of 13 and 61 in the exact fourth-power case.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private theorem coprime_twelve {u p : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : 131 * 21491 * sigma 1 u = 13 * 61^3 * u)
    (hs : ∀ q ∈ u.primeFactors, q % 3 = 2) (hp : p ∈ u.primeFactors) :
    Nat.Coprime 12 (u.factorization p + 1) := by
  have he := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq p
    (Nat.prime_of_mem_primeFactors hp))
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ u.factorization p + 1)
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr (three_not_dvd_residual_length hu h hs hp)
  exact (h2.mul_left h2).mul_left h3

private theorem order_dvd_both {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : (p : ZMod q) ≠ 1) (hs : q ∣ sigma 1 (p^e)) :
    orderOf (p : ZMod q) ∣ q - 1 ∧ orderOf (p : ZMod q) ∣ e+1 := by
  let : Fact q.Prime := ⟨hq⟩
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp hq, ite_eq_right hne] at hs
  have hzero : (p : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, orderOf_zero, zero_dvd_iff] at hs
    omega
  exact ⟨ZMod.orderOf_dvd_card_sub_one hzero, hs⟩

/-- In this residual square a supplier of 13 is one modulo 13 and its length
is a multiple of 13. A supplier of 61 has length divisible by 5 or 61. -/
theorem residual_supplier_lengths {u p : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : 131 * 21491 * sigma 1 u = 13 * 61^3 * u)
    (hs : ∀ q ∈ u.primeFactors, q % 3 = 2) (hp : p ∈ u.primeFactors) :
    (13 ∣ sigma 1 (p ^ u.factorization p) → p % 13 = 1 ∧ 13 ∣ u.factorization p + 1) ∧
    (61 ∣ sigma 1 (p ^ u.factorization p) → 5 ∣ u.factorization p + 1 ∨ 61 ∣ u.factorization p + 1) := by
  have hcop := coprime_twelve hu hsq h hs hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  constructor
  · intro h13
    have h1 : (p : ZMod 13) = 1 := by
      by_contra hne
      obtain ⟨hgroup, hlen⟩ := order_dvd_both hprime (by decide) hne h13
      have hg := Nat.dvd_gcd hgroup hlen
      change _ ∣ Nat.gcd 12 (u.factorization p + 1) at hg
      rw [hcop.gcd_eq_one] at hg
      exact hne (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hg))
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast] at hv
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hprime (by decide), ite_eq_left h1] at h13
    exact ⟨hv, h13⟩
  · intro h61
    by_cases h1 : (p : ZMod 61) = 1
    · right
      rwa [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hprime (by decide), ite_eq_left h1] at h61
    · obtain ⟨hgroup, hlen⟩ := order_dvd_both hprime (by decide) h1 h61
      have h5 : orderOf (p : ZMod 61) ∣ 5 :=
        (hcop.coprime_dvd_right hlen).symm.dvd_of_dvd_mul_left (show _ ∣ 12*5 from hgroup)
      have he := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left
        (fun h => h1 (orderOf_eq_one_iff.mp h))
      exact Or.inl (he ▸ hlen)

private theorem target_of_order {u p q n : ℕ} (hu : u ≠ 0)
    (h : 131 * 21491 * sigma 1 u = 13 * 61^3 * u) (hp : p ∈ u.primeFactors)
    (hq : q.Prime) (hn : 1 < n) (h13 : 13 ∣ n) (hl : n ∣ u.factorization p + 1)
    (ho : orderOf (p : ZMod q) = n) (hpred : n ∣ q-1) :
    q ∈ u.primeFactors ∧ q ≠ p ∧ 13 ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hq13 := h13.trans hpred
  have hn1 : (p : ZMod q) ≠ 1 := by intro h; rw [h, orderOf_one] at ho; omega
  have hd : q ∣ sigma 1 (p ^ u.factorization p) := by
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff (Nat.prime_of_mem_primeFactors hp) hq,
      ite_eq_right hn1, ho]
    exact hl
  have hd' : q ∣ sigma 1 u := hd.trans (by
    rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu]
    exact dvd_prod_of_mem _ hp)
  have hnu : q ∣ u := (hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hd' (131*21491))).resolve_left (by
    intro hb
    rcases hq.dvd_mul.mp hb with hc | hc
    · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13)).mp hc
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 61)).mp (hq.dvd_of_dvd_pow hc)
      omega)
  refine ⟨Nat.mem_primeFactors.mpr ⟨hq,hnu,hu⟩, ?_, hq13⟩
  rintro rfl
  rw [ZMod.natCast_self, orderOf_zero] at ho
  omega

/-- A common supplier forces two distinct additional residual prime factors.
The first has order 13 and the second has order 65 or 793. The source and
both targets are 14 modulo 39. -/
theorem joint_supplier_forces_two_targets {u p : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : 131 * 21491 * sigma 1 u = 13 * 61^3 * u)
    (hs : ∀ q ∈ u.primeFactors, q % 3 = 2) (hp : p ∈ u.primeFactors)
    (h13 : 13 ∣ sigma 1 (p ^ u.factorization p)) (h61 : 61 ∣ sigma 1 (p ^ u.factorization p)) :
    p % 39 = 14 ∧ ∃ q ∈ u.primeFactors, ∃ r ∈ u.primeFactors,
      q ≠ p ∧ r ≠ p ∧ q ≠ r ∧ q % 39 = 14 ∧ r % 39 = 14 ∧
      orderOf (p : ZMod q) = 13 ∧ (orderOf (p : ZMod r) = 65 ∨ orderOf (p : ZMod r) = 793) := by
  obtain ⟨hs13, hs61⟩ := residual_supplier_lengths hu hsq h hs hp
  obtain ⟨hp13, hl13⟩ := hs13 h13
  have hp3 := hs p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpge : 3 ≤ p := by have := hprime.two_le; omega
  obtain ⟨q,hq,ho,hpred⟩ := exists_prime_order_prime_pow hprime.one_lt
    (by decide : Nat.Prime 13) (by decide) 0
  simp only [zero_add, pow_one] at ho hpred
  obtain ⟨hqu,hqp,hq13⟩ := target_of_order hu h hp hq (by decide) dvd_rfl hl13 ho hpred
  have hm : ∃ n, (n = 65 ∨ n = 793) ∧ n ∣ u.factorization p + 1 := by
    rcases hs61 h61 with h5 | hl61
    · exact ⟨65, .inl rfl, (by decide : Nat.Coprime 13 5).mul_dvd_of_dvd_of_dvd hl13 h5⟩
    · exact ⟨793, .inr rfl, (by decide : Nat.Coprime 13 61).mul_dvd_of_dvd_of_dvd hl13 hl61⟩
  obtain ⟨n, hn, hlen⟩ := hm
  have hn1 : 1 < n := by rcases hn with rfl|rfl <;> decide
  have hn13 : 13 ∣ n := by rcases hn with rfl|rfl <;> decide
  have hmix : ¬ IsPrimePow n := by
    intro hpow
    obtain ⟨s, _, hunique⟩ := isPrimePow_iff_unique_prime_dvd.mp hpow
    have h13s := hunique 13 ⟨by decide, hn13⟩
    rcases hn with rfl | rfl
    · have := hunique 5 ⟨by decide, by decide⟩; omega
    · have := hunique 61 ⟨by decide, by decide⟩; omega
  obtain ⟨r, hr, hord, hrpred⟩ := exists_prime_order_mixed hpge hn1 hmix
  obtain ⟨hru, hrp, hr13⟩ := target_of_order hu h hp hr hn1 hn13 hlen hord hrpred
  have hqr : q ≠ r := by rintro rfl; rw [ho] at hord; omega
  have hclass {t : ℕ} (ht : t ∈ u.primeFactors) (ht13 : 13 ∣ t-1) : t % 39 = 14 := by
    have := hs t ht
    have := (Nat.prime_of_mem_primeFactors ht).one_lt
    omega
  exact ⟨by omega, q, hqu, r, hru, hqp, hrp, hqr, hclass hqu hq13, hclass hru hr13,
    ho, hord ▸ hn⟩

/-- At most two residual primes in the indicated class excludes every
common supplier, regardless of the size of the rest of the cofactor. -/
theorem no_joint_supplier_of_at_most_two {u p : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : 131 * 21491 * sigma 1 u = 13 * 61^3 * u)
    (hs : ∀ q ∈ u.primeFactors, q % 3 = 2)
    (hc : (u.primeFactors.filter (fun q => q % 39 = 14)).card ≤ 2)
    (hp : p ∈ u.primeFactors) (h13 : 13 ∣ sigma 1 (p ^ u.factorization p)) :
    ¬61 ∣ sigma 1 (p ^ u.factorization p) := by
  intro h61
  obtain ⟨hp14, q, hq, r, hr, hqp, hrp, hqr, hq14, hr14, _⟩ :=
    joint_supplier_forces_two_targets hu hsq h hs hp h13 h61
  have hsub : ({p,q,r} : Finset ℕ) ⊆ u.primeFactors.filter (fun q => q % 39 = 14) := by
    intro t ht
    rcases (show t = p ∨ t = q ∨ t = r by simpa using ht) with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hp, hp14⟩
    · exact mem_filter.mpr ⟨hq, hq14⟩
    · exact mem_filter.mpr ⟨hr, hr14⟩
  have hall := (card_le_card hsub).trans hc
  simp [hqp.symm, hrp.symm, hqr] at hall

end OddPerfect.FiveThirds
