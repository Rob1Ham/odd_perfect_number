module

public import OddPerfect.FiveThirdsElevenTwoLarge
public import OddPerfect.FiveThirdsElevenLengthEleven
import all OddPerfect.FiveThirdsElevenTwoLarge
import OddPerfect.IndexComponent
import OddPerfect.Order
import Mathlib.Tactic.Primality
import Mathlib.Tactic.IntervalCases

/-!
# Two large exponents when thirteen divides the length at 3221

BRANCH_MAP: FIVE_THIRDS_ELEVEN_FOURTHS.
Closure: Exclude the entire 13-divisible length class when at most one prime outside 3221 has exponent at least four.

Brent, Cohen and te Riele's proof-tree rows 7314–7316 contain the factor
chain. The conclusions below use the full residual equation, with arbitrary
size and prime support.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private abbrev chainQ : ℕ := 1247451159302262598804596798564656994853573

-- The Lucas witnesses occur in CountChain35/Primes, primes22.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem primeChainQ : chainQ.Prime := by
  change Nat.Prime 1247451159302262598804596798564656994853573
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 13, 73, 179, 857, 3221, 3643, 6053, 10378063, 107637315400441] },
    .lucas { root := 10, primeFactors := [2, 5, 7, 23] },
    .lucas { root := 2, primeFactors := [2, 3, 607] },
    .lucas { root := 2, primeFactors := [2, 17, 89] },
    .lucas { root := 11, primeFactors := [2, 3, 179, 3221] },
    .lucas { root := 19, primeFactors := [2, 3, 5, 7, 23, 179, 3221] }])

private theorem prime538357 : Nat.Prime 538357 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13, 17, 29] }])

private theorem chainQ_order_121 : orderOf ((chainQ:ℕ) : ZMod 121)=55 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel)
  intro p hp hd
  rw [show (55:ℕ)=5*11 by decide] at hd
  rcases hp.dvd_mul.mp hd with h5 | h11
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime11).mp h11
    decide +kernel

private theorem order538357_eleven : orderOf ((538357:ℕ) : ZMod 11)=10 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel)
  intro p hp hd
  rw [show (10:ℕ)=2*5 by decide] at hd
  rcases hp.dvd_mul.mp hd with h2 | h5
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
    decide +kernel

private theorem no_full_supply_chainQ {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (hm : chainQ∈t.primeFactors) : ¬121 ∣ sigma 1 (chainQ^t.factorization chainQ) := by
  let e := t.factorization chainQ
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (sigma 1 (chainQ^e)) 121).mpr hd
  rw [sigma_one_apply_prime_pow primeChainQ, Nat.cast_sum] at hz
  simp only [Nat.cast_pow] at hz
  have hpow : ((chainQ:ℕ) : ZMod 121)^(e+1)=1 := by
    apply sub_eq_zero.mp
    rw [←geom_sum_mul,hz,zero_mul]
  have hlen := orderOf_dvd_of_pow_eq_one hpow
  rw [chainQ_order_121] at hlen
  have h11 : 11 ∣ e+1 := (by decide : 11 ∣ 55).trans hlen
  have hshort : sigma 1 (chainQ^10) ∣ sigma 1 (chainQ^e) :=
    IndexComponent.sigma_dvd_of_length_dvd (e:=10) primeChainQ h11
  have h23 : 23 ∣ sigma 1 (chainQ^10) := by rw [sigma_one_apply_prime_pow primeChainQ]; decide +kernel
  exact small_output_excluded ht h (q:=23) (by decide) (by decide) (by decide)
    ((h23.trans hshort).trans (component ht hm))

private theorem supplier_outside_chainQ {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (hm : chainQ∈t.primeFactors) :
    ∃ p∈t.primeFactors, p≠chainQ ∧ p≠3221 ∧ 11 ∣ sigma 1 (p^t.factorization p) := by
  let C (p : ℕ) := sigma 1 (p^t.factorization p)
  let rest := ∏ p∈t.primeFactors.erase chainQ, C p
  have hprod : C chainQ * rest=sigma 1 t :=
    (mul_prod_erase _ C hm).trans ((isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht.ne').symm
  have hd : 121 ∣ sigma 1 t := (by decide : (121:ℕ).Coprime 3221).dvd_of_dvd_mul_left
    (h ▸ dvd_mul_of_dvd_left (by decide : 121 ∣ 3267) t)
  have hrst : 11 ∣ rest := by
    by_contra hn
    have hc := (prime11.coprime_iff_not_dvd.mpr hn).pow_left 2
    have hprod' : 11^2 ∣ C chainQ * rest := hprod ▸ hd
    exact no_full_supply_chainQ ht h hm (hc.dvd_of_dvd_mul_right hprod')
  obtain ⟨p, hp, hs⟩ := (prime11.prime.dvd_finsetProd_iff _).mp hrst
  obtain ⟨hne,hpm⟩ := mem_erase.mp hp
  refine ⟨p,hpm,hne,?_,hs⟩
  rintro rfl
  exact (eleven_3221_external_supply ht h).2.1 hs

/-- An eleven-supplying prime and a distinct named prime both have exponent
at least four outside 3221 in every solution of this length class. -/
theorem eleven_two_large_of_thirteen_dvd_length {t : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t) (hlen : 13 ∣ t.factorization 3221+1) :
    ∃ p∈t.primeFactors, ∃ q∈t.primeFactors, p≠3221 ∧ q≠3221 ∧ p≠q ∧
      4≤t.factorization p ∧ 4≤t.factorization q ∧ 11 ∣ sigma 1 (p^t.factorization p) ∧
      (q=1247451159302262598804596798564656994853573 ∨ q=538357) := by
  have h3221 := Nat.mem_primeFactors.mpr ⟨prime3221,(eleven_cofactor_shape ht h).2.2.2.1,ht.ne'⟩
  have hfact : sigma 1 (3221^12)=chainQ := by rw [sigma_one_apply_prime_pow prime3221]; decide +kernel
  have hshort : sigma 1 (3221^12) ∣ sigma 1 (3221^t.factorization 3221) :=
    IndexComponent.sigma_dvd_of_length_dvd (e:=12) prime3221 hlen
  have hQd := hshort.trans (component ht h3221)
  rw [hfact] at hQd
  have hQ := output_mem ht h primeChainQ (by decide +kernel) hQd
  obtain ⟨p,hpm,hpQ,hp3221,hsup⟩ := supplier_outside_chainQ ht h hQ
  have hp4 := four_of_not_two ht h hpm (fun e => eleven_not_dvd_prime_square_sigma
    (Nat.prime_of_mem_primeFactors hpm) (e ▸ hsup))
  by_cases he : t.factorization chainQ=2
  · have h538 : 538357 ∣ sigma 1 (chainQ^2) := by rw [sigma_one_apply_prime_pow primeChainQ]; decide +kernel
    have hcQ := component ht hQ
    rw [he] at hcQ
    have hm := output_mem ht h prime538357 (by decide +kernel) (h538.trans hcQ)
    have h4 := four_of_not_two ht h hm (by
      intro h2
      have h19 : 19 ∣ sigma 1 (538357^2) := by rw [sigma_one_apply_prime_pow prime538357]; decide +kernel
      have hc := component ht hm
      rw [h2] at hc
      exact small_output_excluded ht h (q:=19) (by decide) (by decide) (by decide) (h19.trans hc))
    have hne : p≠538357 := by
      rintro rfl
      rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff prime538357 prime11,
        ite_eq_right (by decide : ((538357:ℕ) : ZMod 11)≠1),order538357_eleven] at hsup
      have heven := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp
        (eleven_cofactor_shape ht h).2.1 538357 prime538357)
      have h2 := (by decide : 2 ∣ 10).trans hsup
      omega
    exact ⟨p,hpm,538357,hm,hp3221,by decide +kernel,hne,hp4,h4,hsup,Or.inr rfl⟩
  · exact ⟨p,hpm,chainQ,hQ,hp3221,by decide +kernel,hpQ,hp4,four_of_not_two ht h hQ he,hsup,Or.inl rfl⟩

theorem eleven_single_large_excluded_of_thirteen_dvd_length {t : ℕ} (ht : 0<t)
    (hlen : 13 ∣ t.factorization 3221+1)
    (honly : ∃ a, ∀ p∈t.primeFactors, p≠3221 → 4≤t.factorization p → p=a) :
    3221*sigma 1 t≠3267*t := by
  intro h
  obtain ⟨p,hpm,q,hqm,hp,hq,hne,hp4,hq4,_⟩ := eleven_two_large_of_thirteen_dvd_length ht h hlen
  obtain ⟨a,ha⟩ := honly
  exact hne ((ha p hpm hp hp4).trans (ha q hqm hq hq4).symm)

/-- With at most one other exponent at least four, the exponent at 3221 is
at least sixteen. -/
theorem eleven_3221_exponent_ge_sixteen_of_single_large {t : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t)
    (honly : ∃ a, ∀ p∈t.primeFactors, p≠3221 → 4≤t.factorization p → p=a) :
    16≤t.factorization 3221 := by
  have h3 : ¬3 ∣ t.factorization 3221+1 := fun hl => eleven_single_large_excluded ht hl honly h
  have h11 : ¬11 ∣ t.factorization 3221+1 := by
    intro hl
    obtain ⟨a,ha⟩ := honly
    exact eleven_single_six_excluded_of_eleven_dvd_length ht hl
      ⟨a,fun p hp hn he => ha p hp hn ((by decide : 4≤6).trans he)⟩ h
  have h13 : ¬13 ∣ t.factorization 3221+1 := fun hl =>
    eleven_single_large_excluded_of_thirteen_dvd_length ht hl honly h
  have hcop := (eleven_3221_length_coprime ht h).symm
  have h5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_left (by decide : 5 ∣ 5*7*23))
  have h7 := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_left (by decide : 7 ∣ 5*7*23))
  obtain ⟨_,sq,_,h3221,_⟩ := eleven_cofactor_shape ht h
  have hpos := prime3221.factorization_pos_of_dvd ht.ne' h3221
  have hev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp sq 3221 prime3221)
  have cases {n : ℕ} (hn : n<16) : n=0 ∨ n%2=1 ∨ 3∣n+1 ∨ 5∣n+1 ∨
      7∣n+1 ∨ 11∣n+1 ∨ 13∣n+1 := by
    interval_cases n <;> decide +kernel
  by_contra! hsmall
  rcases cases hsmall with h0 | hodd | d3 | d5 | d7 | d11 | d13
  · omega
  · omega
  · exact h3 d3
  · exact h5 d5
  · exact h7 d7
  · exact h11 d11
  · exact h13 d13

end OddPerfect.FiveThirds
