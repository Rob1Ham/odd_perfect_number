module

public import OddPerfect.FiveThirdsSuppliers
import OddPerfect.FiveThirdsPhi35Square
import OddPerfect.CyclotomicOrders
import OddPerfect.CyclotomicFactorizationSupply
import OddPerfect.OddGeometricSquares
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Distinct residual targets at exact multiplicative orders

BRANCH_MAP: ROOT (five-thirds).
Closure: The order-7, order-25 and order-35 blocks force two distinct residual
targets apiece. An order-175 target would require a seventh available prime.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset Polynomial

private noncomputable abbrev block (p d : ℕ) : ℕ :=
  ((cyclotomic d ℤ).eval (p : ℤ)).natAbs

private theorem block_dvd_sigma {t p d : ℕ} (ht : t ≠ 0) (hp : p ∈ t.primeFactors)
    (hd : 1 < d) (hl : d ∣ t.factorization p + 1) : block p d ∣ sigma 1 t := by
  have hpoly := cyclotomic_dvd_geom_sum_of_dvd ℤ hl (by omega : d ≠ 1)
  obtain ⟨v,hv⟩ := hpoly
  have he := congrArg (Polynomial.eval (p : ℤ)) hv
  simp only [eval_finsetSum, eval_pow, eval_X, eval_mul] at he
  have he' : (↑(sigma 1 (p ^ t.factorization p)) : ℤ) = (cyclotomic d ℤ).eval (p : ℤ) * v.eval (p : ℤ) := by
    simpa only [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.cast_sum, Nat.cast_pow] using he
  have hb : block p d ∣ sigma 1 (p ^ t.factorization p) :=
    ⟨(v.eval (p : ℤ)).natAbs, by simpa only [block, Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs he'⟩
  apply hb.trans
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht]
  exact dvd_prod_of_mem _ hp

private theorem seven_not_dvd_sigma {t : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hs : ∀ q ∈ t.primeFactors, q % 3 = 2) : ¬7 ∣ sigma 1 t := by
  intro h7
  have hdiv : 7 ∣ 13*61^3*t := h ▸ dvd_mul_of_dvd_right h7 (131*21491)
  have h7t : 7 ∣ t := ((by decide : Nat.Prime 7).dvd_mul.mp hdiv).resolve_left (by decide)
  have := hs 7 (Nat.mem_primeFactors.mpr ⟨by decide,h7t,ht⟩)
  omega

private theorem away_from_fixed {q d : ℕ} (hq : q.Prime) (hpred : d ∣ q-1)
    (h12 : ¬d ∣ 12) (h60 : ¬d ∣ 60) : ¬q ∣ 13*61^3 := by
  intro hb
  rcases hq.dvd_mul.mp hb with h13 | h61
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13)).mp h13
    subst q; exact h12 hpred
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 61)).mp (hq.dvd_of_dvd_pow h61)
    subst q; exact h60 hpred

private theorem block_prime_order {t p d q : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hs : ∀ q ∈ t.primeFactors, q % 3 = 2) (hp : p ∈ t.primeFactors)
    (hd : 1<d) (h175 : d ∣ 175) (h12 : ¬d ∣ 12) (h60 : ¬d ∣ 60)
    (hl : d ∣ t.factorization p + 1) (hq : q.Prime) (hqb : q ∣ block p d) :
    q ∈ t.primeFactors.erase p ∧ orderOf (p : ZMod q) = d := by
  have hqs := hqb.trans (block_dvd_sigma ht hp hd hl)
  have hqd : ¬ q ∣ d := by
    intro hqd
    have hq175 : q ∣ 5^2*7 := hqd.trans h175
    rcases hq.dvd_mul.mp hq175 with h5 | h7
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h5)
      exact residual_five_not_dvd_sigma ht h (he ▸ hqs)
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h7
      exact seven_not_dvd_sigma ht h hs (he ▸ hqs)
  have hqint : (q : ℤ) ∣ (cyclotomic d ℤ).eval (p : ℤ) :=
    Int.dvd_natAbs.mp (by exact_mod_cast hqb)
  obtain ⟨hpq,_,_,ho,hpred,_⟩ := cyclotomic_dual_splitting_of_dvd_eval_cyclotomic
    (Nat.prime_of_mem_primeFactors hp) hq hd hqd hqint
  have hqt := (hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hqs (131*21491))).resolve_left (away_from_fixed hq hpred h12 h60)
  exact ⟨mem_erase.mpr ⟨hpq.symm,Nat.mem_primeFactors.mpr ⟨hq,hqt,ht⟩⟩,ho⟩

private theorem two_primes_of_block {n : ℕ} (hm : n % 3 = 1) (hn : ¬IsSquare n)
    (hres : ∀ q : ℕ, q.Prime → q ∣ n → q % 3 = 2) :
    ∃ q r : ℕ, q.Prime ∧ q ∣ n ∧ r.Prime ∧ r ∣ n ∧ q ≠ r := by
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by rintro rfl; exact hn (by simp))
  by_contra! h
  have he := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : n ≠ 0)
    (p:=q) (fun {r} hr hrd => (h q r hq hqd hr hrd).symm)
  rcases Nat.even_or_odd n.primeFactorsList.length with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact hn ⟨q^k, by rw [he, hk, pow_add]⟩
  · have h3 : q ≡ 2 [MOD 3] := hres q hq hqd
    have hb : q^2 ≡ 1 [MOD 3] := h3.pow 2
    have hc : q^(2*k+1) ≡ 2 [MOD 3] := by
      rw [pow_succ, pow_mul]
      simpa only [one_pow,one_mul] using (hb.pow k).mul h3
    change q^(2*k+1) % 3 = _ at hc
    have hnq : n = q^(2*k+1) := he.trans (congrArg (q^·) hk)
    omega

private theorem two_orders_of_block {t p d : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hs : ∀ q ∈ t.primeFactors, q % 3 = 2) (hp : p ∈ t.primeFactors)
    (hd : 1<d) (h175 : d ∣ 175) (h12 : ¬d ∣ 12) (h60 : ¬d ∣ 60)
    (hl : d ∣ t.factorization p + 1) (hm : block p d % 3 = 1) (hn : ¬IsSquare (block p d)) :
    ∃ q ∈ t.primeFactors.erase p, ∃ r ∈ t.primeFactors.erase p, q ≠ r ∧
      orderOf (p : ZMod q) = d ∧ orderOf (p : ZMod r) = d := by
  have H := fun q => @block_prime_order t p d q ht h hs hp hd h175 h12 h60 hl
  obtain ⟨q,r,hq,hqd,hr,hrd,hne⟩ := two_primes_of_block hm hn
    (fun q hq hqd => hs q (mem_of_mem_erase (H q hq hqd).1))
  exact ⟨q,(H q hq hqd).1,r,(H r hr hrd).1,hne,(H q hq hqd).2,(H r hr hrd).2⟩

private theorem geom_mod_congr {b c : ℕ} (h : b ≡ c [MOD 3]) (n : ℕ) :
    geometricBlock b n ≡ geometricBlock c n [MOD 3] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [geometricBlock, sum_range_succ] at ih ⊢
    exact ih.add (h.pow n)

private theorem block_seven (p : ℕ) : block p 7 = geometricBlock p 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he : (cyclotomic 7 ℤ).eval (p : ℤ) = (geometricBlock p 7 : ℕ) := by
    simp [cyclotomic_prime, geometricBlock, eval_finsetSum]
  simp only [block,he,Int.natAbs_natCast]

private theorem block_twenty_five (p : ℕ) : block p 25 = geometricBlock (p^5) 5 := by
  have H := cyclotomic_prime_pow_eq_geom_sum (R:=ℤ) (n:=1) (by decide : Nat.Prime 5)
  have he : (cyclotomic 25 ℤ).eval (p : ℤ) = (geometricBlock (p^5) 5 : ℕ) := by
    rw [show 25=5^(1+1) by decide,H]
    simp [geometricBlock, eval_finsetSum]
  simp only [block,he,Int.natAbs_natCast]

/-- A length divisible by seven forces two distinct residual primes of exact order seven. -/
theorem residual_two_order_seven {t p : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hs : ∀ q ∈ t.primeFactors, q % 3 = 2) (hp : p ∈ t.primeFactors)
    (hl : 7 ∣ t.factorization p + 1) :
    ∃ q ∈ t.primeFactors.erase p, ∃ r ∈ t.primeFactors.erase p, q ≠ r ∧
      orderOf (p : ZMod q) = 7 ∧ orderOf (p : ZMod r) = 7 := by
  apply two_orders_of_block ht h hs hp (by decide) (by decide) (by decide) (by decide) hl
  · rw [block_seven]
    exact (geom_mod_congr (show p ≡ 2 [MOD 3] from hs p hp) 7).trans (by decide : geometricBlock 2 7 ≡ 1 [MOD 3])
  · rw [block_seven,geometricBlock_isSquare_iff_of_odd_length
      (Nat.prime_of_mem_primeFactors hp).one_lt (by decide) (by decide)]
    omega

/-- A length divisible by 25 forces two distinct residual primes of exact order 25. -/
theorem residual_two_order_twenty_five {t p : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hs : ∀ q ∈ t.primeFactors, q % 3 = 2) (hp : p ∈ t.primeFactors)
    (hl : 25 ∣ t.factorization p + 1) :
    ∃ q ∈ t.primeFactors.erase p, ∃ r ∈ t.primeFactors.erase p, q ≠ r ∧
      orderOf (p : ZMod q) = 25 ∧ orderOf (p : ZMod r) = 25 := by
  apply two_orders_of_block ht h hs hp (by decide) (by decide) (by decide) (by decide) hl
  · rw [block_twenty_five]
    exact (geom_mod_congr ((show p ≡ 2 [MOD 3] from hs p hp).pow 5) 5).trans (by decide : geometricBlock (2^5) 5 ≡ 1 [MOD 3])
  · have hlarge : 3 < p^5 := lt_of_lt_of_le (by decide : 3 < 2^5)
      (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le 5)
    rw [block_twenty_five,geometricBlock_isSquare_iff_of_odd_length
      (by omega : 1<p^5) (by decide) (by decide)]
    omega

/-- The nonsquare cyclotomic value at 35 forces two exact-order targets. -/
theorem residual_two_order_thirty_five {t p : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hs : ∀ q ∈ t.primeFactors, q % 3 = 2) (hp : p ∈ t.primeFactors)
    (hbig : 1000000 ≤ p) (hl : 35 ∣ t.factorization p + 1) :
    ∃ q ∈ t.primeFactors.erase p, ∃ r ∈ t.primeFactors.erase p, q ≠ r ∧
      orderOf (p : ZMod q) = 35 ∧ orderOf (p : ZMod r) = 35 :=
  two_orders_of_block ht h hs hp (by decide) (by decide) (by decide) (by decide) hl
    (phi35_natAbs_mod_three hbig (hs p hp)) (phi35_natAbs_not_isSquare hbig)

/-- An odd divisor of a component length that cannot occur as an order at 13 or 61
is realized by another prime of the residual cofactor. -/
theorem residual_order_of_odd_length {t p d : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hp : p ∈ t.primeFactors) (hp3 : 3 ≤ p) (hd : 1 < d) (hodd : Odd d)
    (h12 : ¬d ∣ 12) (h60 : ¬d ∣ 60) (hl : d ∣ t.factorization p + 1) :
    ∃ q ∈ t.primeFactors.erase p, orderOf (p : ZMod q) = d ∧ d ∣ q-1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  obtain ⟨q,hq,ho,hpred⟩ : ∃ q : ℕ, q.Prime ∧ orderOf (p : ZMod q) = d ∧ d ∣ q-1 := by
    by_cases hpow : IsPrimePow d
    · obtain ⟨l,k,hlp,rfl⟩ := (isPrimePow_iff_pow_succ d).mp hpow
      exact exists_prime_order_prime_pow hpr.one_lt (Nat.prime_iff.mpr hlp)
        (hodd.of_dvd_nat (dvd_pow_self _ (Nat.succ_ne_zero k))) k
    · exact exists_prime_order_mixed hp3 hd hpow
  let : Fact q.Prime := ⟨hq⟩
  have hne : (p : ZMod q) ≠ 1 := by intro hh; rw [hh,orderOf_one] at ho; omega
  have hqc : q ∣ sigma 1 (p ^ t.factorization p) := by
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hpr hq, ite_eq_right hne, ho]
    exact hl
  have hqt : q ∣ sigma 1 t := hqc.trans (by
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht]
    exact dvd_prod_of_mem _ hp)
  have hmem := (hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hqt (131*21491))).resolve_left
    (away_from_fixed hq hpred h12 h60)
  have hqp : q ≠ p := by rintro rfl; rw [ZMod.natCast_self,orderOf_zero] at ho; omega
  exact ⟨q,mem_erase.mpr ⟨hqp,Nat.mem_primeFactors.mpr ⟨hq,hmem,ht⟩⟩,ho,hpred⟩

end OddPerfect.FiveThirds
