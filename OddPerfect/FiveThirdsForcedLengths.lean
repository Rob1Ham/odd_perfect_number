module

public import OddPerfect.FiveThirdsSupplierResidue
public import OddPerfect.FiveThirdsLengths
import OddPerfect.IndexSieveCore
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# Forbidden lengths at the forced primes 131 and 21491

BRANCH_MAP: A1.
Closure: The forced prime outputs at small divisors of the two component lengths
exclude every exponent below 30 at 131 and below 28 at 21491, and all multiples
of the forbidden lengths at arbitrary exponents.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- The fixed divisor 131 makes an additional divisor 23 too abundant. -/
theorem residual_twenty_three_not_dvd_sigma {u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u) :
    ¬23 ∣ sigma 1 u := by
  intro hout
  have hd : 23 ∣ u := ((by decide : Nat.Prime 23).dvd_mul.mp
    (h ▸ dvd_mul_of_dvd_right hout (131*21491))).resolve_left (by decide)
  have hpair := (by decide : Nat.Coprime 23 131).mul_dvd_of_dvd_of_dvd hd
    (FiveThirdsCofactor.residual_forced_primes h).1
  have hindex : u.abundancyIndex = (13 * 61^3 : ℚ) / (131 * 21491) := by
    rw [Nat.abundancyIndex, ← sigma_one_apply, div_eq_div_iff (by positivity) (by norm_num)]
    exact_mod_cast (show sigma 1 u * (131 * 21491) = 13 * 61^3 * u by
      rw [Nat.mul_comm (sigma 1 u)]; exact h)
  have hmono := Nat.abundancyIndex_le_of_dvd hu hpair
  rw [hindex] at hmono
  have hbound : (13 * 61^3 : ℚ) / (131 * 21491) < (23*131 : ℕ).abundancyIndex := by
    rw [Nat.abundancyIndex]
    decide +kernel
  exact hmono.not_gt hbound

private theorem prime_large_output : Nat.Prime 291092780479 := by
  apply lucas_primality 291092780479 (3 : ZMod 291092780479)
  · decide +kernel
  · intro q hq hd
    rw [show 291092780479-1 = 2*3*17*43*149*445427 by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 43),
      Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 149),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 445427)] at hd
    rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide +kernel

private theorem excludes_short_component {p d q u : ℕ} (hu : u ≠ 0)
    (hp : p ∈ u.primeFactors) (hd : 0 < d) (hout : q ∣ sigma 1 (p^(d-1)))
    (hbad : ¬q ∣ sigma 1 u) : ¬d ∣ u.factorization p + 1 := by
  intro hl
  apply hbad
  apply (hout.trans (sigma_dvd_of_length_dvd (Nat.prime_of_mem_primeFactors hp) hd hl)).trans
  rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu]
  exact dvd_prod_of_mem _ hp

/-- Each listed prime is excluded as a divisor of the specified length. -/
theorem residual_forced_length_exclusions {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q % 3 = 2) :
    (∀ k ∈ ({2,3,5,7,11,13,17,19,23,29} : Finset ℕ), ¬k ∣ u.factorization 131 + 1) ∧
    (∀ k ∈ ({2,3,5,7,11,13,17,19,23} : Finset ℕ), ¬k ∣ u.factorization 21491 + 1) := by
  obtain ⟨hpu, hru⟩ := FiveThirdsCofactor.residual_forced_primes h
  have h131 : Nat.Prime 131 := by norm_num
  have h21491 : Nat.Prime 21491 := by norm_num
  have hp := Nat.mem_primeFactors.mpr ⟨h131,hpu,hu⟩
  have hr := Nat.mem_primeFactors.mpr ⟨h21491,hru,hu⟩
  have odd_len (p : ℕ) (hprime : p.Prime) : ¬2 ∣ u.factorization p + 1 := by
    have := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq p hprime)
    omega
  have h5 := residual_five_not_dvd_sigma hu h
  have h23 := residual_twenty_three_not_dvd_sigma hu h
  constructor
  · intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact odd_len _ h131
    · exact three_not_dvd_residual_length hu h hs hp
    · apply excludes_short_component hu hp (by decide) _ h5
      rw [sigma_one_apply_prime_pow h131]; decide
    · exact residual_forbids_order (q := 127) hu h hs hp (by norm_num) (by decide) (by decide)
        (by decide) (by decide)
    · apply excludes_short_component hu hp (by decide) _ h23
      rw [sigma_one_apply_prime_pow h131]; decide
    · exact residual_forbids_order (q := 79) hu h hs hp (by norm_num) (by decide) (by decide)
        (by decide) (by decide)
    · exact residual_forbids_order (q := 291092780479) hu h hs hp prime_large_output (by decide)
        (by decide) (by decide) (by decide)
    · exact residual_forbids_order (q := 571) hu h hs hp (by norm_num) (by decide) (by decide)
        (by decide) (by decide)
    · exact residual_forbids_order (q := 139) hu h hs hp (by norm_num) (by decide) (by decide)
        (by decide) (by decide)
    · exact residual_forbids_order (q := 3307) hu h hs hp (by norm_num) (by decide) (by decide)
        (by decide) (by decide)
  · intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact odd_len _ h21491
    · exact three_not_dvd_residual_length hu h hs hr
    · apply excludes_short_component hu hr (by decide) _ h5
      rw [sigma_one_apply_prime_pow h21491]; decide
    · exact residual_forbids_order (q := 1009) hu h hs hr (by norm_num) (by decide) (by decide)
        (by decide) (by decide)
    · apply excludes_short_component hu hr (by decide) _ h23
      rw [sigma_one_apply_prime_pow h21491]; decide
    · exact residual_forbids_order (q := 8581) hu h hs hr (by norm_num) (by decide) (by decide)
        (by decide) (by decide)
    · exact residual_forbids_order (q := 380461) hu h hs hr (by norm_num) (by decide) (by decide)
        (by decide) (by decide)
    · exact residual_forbids_order (q := 196879) hu h hs hr (by norm_num) (by decide) (by decide)
        (by decide) (by decide)
    · exact residual_forbids_order (q := 3313) hu h hs hr (by norm_num) (by decide) (by decide)
        (by decide) (by decide)

/-- The forced components satisfy 131³⁰ ∣ u and 21491²⁸ ∣ u in valuation form. -/
theorem residual_forced_exponent_bounds {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q % 3 = 2) :
    30 ≤ u.factorization 131 ∧ 28 ≤ u.factorization 21491 := by
  obtain ⟨hp, hr⟩ := residual_forced_length_exclusions hu hsq h hs
  obtain ⟨hpu, hru⟩ := FiveThirdsCofactor.residual_forced_primes h
  have hpi := ((by norm_num : Nat.Prime 131).dvd_iff_one_le_factorization hu).mp hpu
  have hri := ((by norm_num : Nat.Prime 21491).dvd_iff_one_le_factorization hu).mp hru
  constructor
  · by_contra! hsmall
    let L : Fin 31 := ⟨u.factorization 131 + 1, by omega⟩
    have hfinite : ∀ m : Fin 31, 2 ≤ m.val →
        ∃ k ∈ ({2,3,5,7,11,13,17,19,23,29} : Finset ℕ), k ∣ m.val := by decide +kernel
    obtain ⟨k, hk, hd⟩ := hfinite L (by dsimp [L]; omega)
    exact hp k hk hd
  · by_contra! hsmall
    let L : Fin 29 := ⟨u.factorization 21491 + 1, by omega⟩
    have hfinite : ∀ m : Fin 29, 2 ≤ m.val →
        ∃ k ∈ ({2,3,5,7,11,13,17,19,23} : Finset ℕ), k ∣ m.val := by decide +kernel
    obtain ⟨k, hk, hd⟩ := hfinite L (by dsimp [L]; omega)
    exact hr k hk hd

end OddPerfect.FiveThirds
