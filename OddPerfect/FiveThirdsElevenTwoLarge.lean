module

public import OddPerfect.FiveThirdsElevenSupplier
import OddPerfect.Order
import OddPerfect.IndexSieveCore
import OddPerfect.HarmonicTau5.Primes05
import Mathlib.Tactic.NormNum.Prime

/-!
# Two large exponents when the 3221 component has length divisible by three

BRANCH_MAP: ROOT (five-thirds).
Closure: This rules out the entire family with a single additional large
exponent when the exponent at 3221 is two modulo three, for arbitrary support.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private abbrev r : ℕ := 10378063

private theorem primeR : r.Prime := HarmonicChain.htauPrime5_10378063
private theorem prime3221 : Nat.Prime 3221 := HarmonicChain.htauPrime5_3221
private theorem prime769 : Nat.Prime 769 := by norm_num
private theorem prime11 : Nat.Prime 11 := by decide

private theorem component {t p : ℕ} (ht : 0<t) (hm : p∈t.primeFactors) :
    sigma 1 (p^t.factorization p) ∣ sigma 1 t := by
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht.ne']
  exact dvd_prod_of_mem _ hm

private theorem output_mem {t q : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (hq : q.Prime) (hn : ¬q ∣ 3267) (hd : q ∣ sigma 1 t) : q∈t.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hd 3221)).resolve_left hn,ht.ne'⟩

private theorem small_output_excluded {t q : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (hq : q.Prime) (hn : ¬q ∣ 3267) (hsmall : q<73) : ¬q ∣ sigma 1 t := by
  intro hd
  exact hsmall.not_ge ((eleven_cofactor_shape ht h).2.2.2.2 q hq
    (Nat.dvd_of_mem_primeFactors (output_mem ht h hq hn hd)))

private theorem order121 : orderOf ((r:ℕ) : ZMod 121)=55 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel)
  intro p hp hd
  rw [show (55:ℕ)=5*11 by decide] at hd
  rcases hp.dvd_mul.mp hd with h5 | h11
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime11).mp h11
    decide +kernel

/-- A second copy of 11 at this component would also produce the forbidden 23. -/
private theorem no_double_eleven {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (hm : r∈t.primeFactors) : ¬121 ∣ sigma 1 (r^t.factorization r) := by
  let e := t.factorization r
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (sigma 1 (r^e)) 121).mpr hd
  rw [sigma_one_apply_prime_pow primeR, Nat.cast_sum] at hz
  simp only [Nat.cast_pow] at hz
  have hp : ((r:ℕ) : ZMod 121)^(e+1)=1 := by
    apply sub_eq_zero.mp
    rw [←geom_sum_mul,hz,zero_mul]
  have hlen := orderOf_dvd_of_pow_eq_one hp
  rw [order121] at hlen
  have h23 : 23 ∣ sigma 1 (r^e) := by
    rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff primeR (by decide : Nat.Prime 23),
      ite_eq_right (by decide : ((r:ℕ) : ZMod 23)≠1)]
    let : Fact (Nat.Prime 11) := ⟨prime11⟩
    have ho : orderOf ((r:ℕ) : ZMod 23)=11 := orderOf_eq_prime (by decide) (by decide)
    rw [ho]
    exact (by decide : 11 ∣ 55).trans hlen
  exact small_output_excluded ht h (q:=23) (by decide) (by decide) (by decide)
    (h23.trans (component ht hm))

private theorem other_supplier {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (hm : r∈t.primeFactors) :
    ∃ p∈t.primeFactors, p≠r ∧ p≠3221 ∧ 11 ∣ sigma 1 (p^t.factorization p) := by
  let C (p : ℕ) := sigma 1 (p^t.factorization p)
  let rest := ∏ p∈t.primeFactors.erase r, C p
  have hprod : C r * rest=sigma 1 t :=
    (mul_prod_erase _ C hm).trans ((isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht.ne').symm
  have hd : 121 ∣ sigma 1 t := (by decide : (121:ℕ).Coprime 3221).dvd_of_dvd_mul_left
    (h ▸ dvd_mul_of_dvd_left (by decide : 121 ∣ 3267) t)
  have hrst : 11 ∣ rest := by
    by_contra hn
    have hc := (prime11.coprime_iff_not_dvd.mpr hn).pow_left 2
    have hprod' : 11^2 ∣ C r * rest := hprod ▸ hd
    exact no_double_eleven ht h hm (hc.dvd_of_dvd_mul_right hprod')
  obtain ⟨p, hp, hs⟩ := (prime11.prime.dvd_finsetProd_iff _).mp hrst
  obtain ⟨hne,hpm⟩ := mem_erase.mp hp
  refine ⟨p,hpm,hne,?_,hs⟩
  rintro rfl
  exact (eleven_3221_external_supply ht h).2.1 hs

private theorem four_of_not_two {t p : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (hm : p∈t.primeFactors) (hne : t.factorization p≠2) : 4≤t.factorization p := by
  have hp := Nat.prime_of_mem_primeFactors hm
  have hp0 := hp.factorization_pos_of_dvd ht.ne' (Nat.dvd_of_mem_primeFactors hm)
  have hev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp (eleven_cofactor_shape ht h).2.1 p hp)
  omega

/-- One large-exponent prime supplies 11. A distinct one is either 10378063 or
769. Both lie outside the component at 3221. -/
theorem eleven_two_large_of_three_dvd_length {t : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t) (hlen : 3 ∣ t.factorization 3221+1) :
    ∃ p∈t.primeFactors, ∃ q∈t.primeFactors, p≠3221 ∧ q≠3221 ∧ p≠q ∧
      4≤t.factorization p ∧ 4≤t.factorization q ∧
      11 ∣ sigma 1 (p^t.factorization p) ∧ (q=10378063 ∨ q=769) := by
  have h3221 := Nat.mem_primeFactors.mpr ⟨prime3221,(eleven_cofactor_shape ht h).2.2.2.1,ht.ne'⟩
  have hrdiv : r ∣ sigma 1 (3221^2) := by rw [sigma_one_apply_prime_pow prime3221]; decide +kernel
  have short : sigma 1 (3221^2) ∣ sigma 1 (3221^t.factorization 3221) :=
    sigma_dvd_of_length_dvd (p:=3221) (e:=t.factorization 3221) (d:=3) prime3221 (by decide) hlen
  have hr := output_mem ht h primeR (by decide +kernel)
    ((hrdiv.trans short).trans (component ht h3221))
  obtain ⟨p,hpm,hpr,hp3221,hsup⟩ := other_supplier ht h hr
  have hp4 := four_of_not_two ht h hpm (fun e => eleven_not_dvd_prime_square_sigma
    (Nat.prime_of_mem_primeFactors hpm) (e ▸ hsup))
  by_cases he : t.factorization r=2
  · have h769 : 769 ∣ sigma 1 (r^2) := by rw [sigma_one_apply_prime_pow primeR]; decide +kernel
    have hcompR := component ht hr
    rw [he] at hcompR
    have hm : 769∈t.primeFactors := output_mem ht h prime769 (by decide) (h769.trans hcompR)
    have h769four := four_of_not_two ht h hm (by
      intro h2
      have h31 : 31 ∣ sigma 1 (769^2) := by rw [sigma_one_apply_prime_pow prime769]; decide +kernel
      have hcomp769 := component ht hm
      rw [h2] at hcomp769
      exact small_output_excluded ht h (q:=31) (by decide) (by decide) (by decide)
        (h31.trans hcomp769))
    have hp769 : p≠769 := by
      rintro rfl
      rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff prime769 prime11,
        ite_eq_right (by decide : ((769:ℕ) : ZMod 11)≠1)] at hsup
      have ho : orderOf ((769:ℕ) : ZMod 11)=2 := orderOf_eq_prime (by decide) (by decide)
      rw [ho] at hsup
      have hev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp (eleven_cofactor_shape ht h).2.1 769 prime769)
      omega
    exact ⟨p,hpm,769,hm,hp3221,by decide,hp769,hp4,h769four,hsup,Or.inr rfl⟩
  · exact ⟨p,hpm,r,hr,hp3221,by decide,hpr,hp4,four_of_not_two ht h hr he,hsup,Or.inl rfl⟩

/-- No choice of a single prime outside 3221 can contain every residual
exponent at least four in this length class. -/
theorem eleven_single_large_excluded {t : ℕ} (ht : 0<t) (hlen : 3 ∣ t.factorization 3221+1)
    (honly : ∃ a, ∀ p∈t.primeFactors, p≠3221 → 4≤t.factorization p → p=a) :
    3221*sigma 1 t≠3267*t := by
  intro h
  obtain ⟨p,hpm,q,hqm,hp,hq,hne,hp4,hq4,_⟩ := eleven_two_large_of_three_dvd_length ht h hlen
  obtain ⟨a,ha⟩ := honly
  exact hne ((ha p hpm hp hp4).trans (ha q hqm hq hq4).symm)

end OddPerfect.FiveThirds
