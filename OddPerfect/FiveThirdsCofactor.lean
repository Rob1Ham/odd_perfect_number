module

public import OddPerfect.NearPerfect
import Mathlib.Tactic.NormNum.Prime

/-!
# Abundancy 5/3 and Cohen's fixed components

BRANCH_MAP: A1

Closure: Exclusion of the exact Cohen cofactor equation rules out the corresponding fixed Euler-component family.

The implication from a positive 5/3 witness to an odd perfect number is due to
Weiner (2000). Cohen (1978), p. 525, computes the residual abundancy at the
components 5, 3², 13² and 61⁴. All balances here use the actual divisor sum.
-/

public section

namespace OddPerfect.FiveThirdsCofactor

open ArithmeticFunction

private theorem index_of_balance {a b n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (h : a * sigma 1 n = b * n) : n.abundancyIndex = (b : ℚ) / a := by
  rw [Nat.abundancyIndex, ← sigma_one_apply, div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast (show sigma 1 n * a = b * n by simpa [Nat.mul_comm a] using h)

private theorem ratio_lt_index {a b n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (lt : b * n < a * sigma 1 n) : (b : ℚ) / a < n.abundancyIndex := by
  rw [Nat.abundancyIndex, ← sigma_one_apply, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show b * n < sigma 1 n * a by simpa [Nat.mul_comm a] using lt)

private theorem avoids_of_index {p n : ℕ} {c : ℚ} (hn : 0 < n)
    (heq : n.abundancyIndex = c) (hgt : c < p.abundancyIndex) : ¬p ∣ n := by
  intro h
  exact (Nat.abundancyIndex_le_of_dvd hn.ne' h).not_gt (heq ▸ hgt)

/-- Basic shape of every positive 5/3 witness, without any bound on its support. -/
theorem witness_shape {d : ℕ} (hd : 0 < d) (h : 3 * sigma 1 d = 5 * d) :
    Odd d ∧ IsSquare d ∧ 3 ∣ d ∧ ¬5 ∣ d ∧ ¬7 ∣ d := by
  have hi := index_of_balance (by decide) hd h
  have hthree : 3 ∣ d := by omega
  have hodd : Odd d := by
    apply Nat.odd_iff.mpr
    have h6 := avoids_of_index (p := 6) hd hi (ratio_lt_index (by decide) (by decide) (by rw [sigma_one_apply]; decide))
    omega
  have hs := (odd_sigma_iff_square_of_odd hodd).mp
    (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hodd; omega) : Odd (sigma 1 d))
  obtain ⟨r, hr⟩ := hs
  have pow_dvd {p : ℕ} (hp : p.Prime) (hpd : p ∣ d) : p^2 ∣ d := by
    rw [hr] at hpd ⊢
    rw [← pow_two] at hpd ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpd) 2
  have h9 := pow_dvd Nat.prime_three hthree
  refine ⟨hodd, ⟨r,hr⟩, hthree, ?_, ?_⟩
  · intro h5
    exact avoids_of_index (p := 45) hd hi (ratio_lt_index (by decide) (by decide) (by rw [sigma_one_apply]; decide))
      ((by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9 h5)
  · intro h7
    exact avoids_of_index (p := 441) hd hi (ratio_lt_index (by decide) (by decide) (by rw [sigma_one_apply]; decide))
      ((by decide : Nat.Coprime 9 49).mul_dvd_of_dvd_of_dvd h9
        (pow_dvd (by decide : Nat.Prime 7) h7))

/-- Weiner's 5/3 test, including the converse for an exact Euler factor five. -/
theorem weiner_iff {d : ℕ} (hd : 0 < d) :
    3 * sigma 1 d = 5 * d ↔ Odd (5*d) ∧ (5*d).Perfect ∧ ¬5 ∣ d := by
  have hs5 : sigma 1 5 = 6 := by rw [sigma_one_apply]; decide
  have hperf : (5*d).Perfect ↔ sigma 1 (5*d) = 2*(5*d) := by
    rw [sigma_one_apply, Nat.perfect_iff_sum_divisors_eq_two_mul (by positivity)]
  constructor
  · intro h
    obtain ⟨ho, _, _, h5, _⟩ := witness_shape hd h
    refine ⟨(Nat.odd_mul.mpr ⟨by decide, ho⟩), hperf.mpr ?_, h5⟩
    rw [isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5), hs5]
    omega
  · rintro ⟨_, hp, h5⟩
    have he := hperf.mp hp
    rw [isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5), hs5] at he
    omega

/-- An unrestricted 65/61 witness already has the coprimality and square
properties needed to put the fixed components back. -/
theorem cofactor_shape {u : ℕ} (hu : 0 < u) (h : 61 * sigma 1 u = 65*u) :
    Odd u ∧ IsSquare u ∧ (2*3*5*13).Coprime u ∧ 61 ∣ u := by
  have hi := index_of_balance (by decide) hu h
  have avoid {p : ℕ} (hp : p.Prime) (hgt : (65:ℚ)/61 < p.abundancyIndex) :
      p.Coprime u := hp.coprime_iff_not_dvd.mpr (avoids_of_index hu hi hgt)
  have prime_bound {p : ℕ} (hp : p.Prime) (hlt : 65 * p < 61 * (p+1)) :
      p.Coprime u := avoid hp (ratio_lt_index (by decide) hp.pos (by
        have hσ : sigma 1 p = p + 1 := by
          simpa [Finset.sum_range_succ, Nat.add_comm] using
            (sigma_one_apply_prime_pow (i := 1) hp)
        rwa [hσ]))
  have h2 := prime_bound Nat.prime_two (by decide)
  have ho : Odd u := Nat.odd_iff.mpr (by have := Nat.prime_two.coprime_iff_not_dvd.mp h2; omega)
  have hs := (odd_sigma_iff_square_of_odd ho).mp
    (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega) : Odd (sigma 1 u))
  exact ⟨ho, hs, ((h2.mul_left (prime_bound Nat.prime_three (by decide))).mul_left
    (prime_bound (by decide : Nat.Prime 5) (by decide))).mul_left
    (prime_bound (by decide : Nat.Prime 13) (by decide)), by omega⟩

/-- The exact component 61² would put a factor of three into the divisor sum.
Since the cofactor is square, its 61-exponent is therefore at least four. -/
theorem sixty_one_fourth_dvd {u : ℕ} (hu : 0 < u) (h : 61 * sigma 1 u = 65*u) :
    61^4 ∣ u := by
  obtain ⟨_, hs, hc, hd⟩ := cofactor_shape hu h
  have hp : Nat.Prime 61 := by decide
  have hpos := hp.factorization_pos_of_dvd hu.ne' hd
  have ⟨k, hk⟩ := Nat.isSquare_iff_even_factorization.mp hs _ hp
  have hne : u.factorization 61 ≠ 2 := by
    intro he
    have hsd : sigma 1 (61^u.factorization 61) ∣ sigma 1 u := by
      rw [isMultiplicative_sigma.multiplicative_factorization _ hu.ne']
      exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hu.ne'⟩)
    rw [he, sigma_one_apply_prime_pow hp] at hsd
    have h3s : 3 ∣ sigma 1 u := (by decide : 3 ∣ ∑ j ∈ Finset.range (2+1), 61^j).trans hsd
    have h3u := Nat.prime_three.coprime_iff_not_dvd.mp
      (hc.coprime_dvd_left (by decide : 3 ∣ 2*3*5*13))
    omega
  exact (hp.pow_dvd_iff_le_factorization hu.ne').mpr (by omega)

/-- Removing the coprime components 3² and 13² is a reversible change of ratio. -/
theorem cohen_iff {u : ℕ} (hc : (3*13).Coprime u) :
    3 * sigma 1 (3^2*13^2*u) = 5*(3^2*13^2*u) ↔ 61 * sigma 1 u = 65*u := by
  have h3 := hc.coprime_dvd_left (by decide : 3 ∣ 3*13)
  have h13 := hc.coprime_dvd_left (by decide : 13 ∣ 3*13)
  rw [isMultiplicative_sigma.map_mul_of_coprime ((h3.pow_left 2).mul_left (h13.pow_left 2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (13^2)),
    sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
  change 3 * ((13*183) * sigma 1 u) = 5*(1521*u) ↔ _
  omega

/-- The valuations give an intrinsic test for membership in Cohen's fixed
3², 13² branch of the 5/3 problem. -/
theorem cohen_exact_components_iff {d : ℕ} (hd : 0 < d) :
    (3 * sigma 1 d = 5*d ∧ d.factorization 3 = 2 ∧ d.factorization 13 = 2) ↔
      ∃ u, d = 3^2*13^2*u ∧ 61 * sigma 1 u = 65*u := by
  have hp3 := Nat.prime_three
  have hp13 : Nat.Prime 13 := by decide
  have exp {u : ℕ} (hu : 0 < u) (p : ℕ) :
      (3^2*13^2*u).factorization p = (3^2*13^2 : ℕ).factorization p + u.factorization p := by
    rw [Nat.factorization_mul (by decide) hu.ne', Finsupp.add_apply]
  have exponent_two {p : ℕ} (hp : p.Prime) (h₂ : p^2 ∣ 3^2*13^2)
      (h₃ : ¬ p^3 ∣ 3^2*13^2) : (3^2*13^2 : ℕ).factorization p = 2 := by
    rw [hp.pow_dvd_iff_le_factorization (by decide)] at h₂ h₃
    omega
  have e3 := exponent_two hp3 (by decide) (by decide)
  have e13 := exponent_two hp13 (by decide) (by decide)
  constructor
  · rintro ⟨h, h3, h13⟩
    have d3 := (hp3.pow_dvd_iff_le_factorization hd.ne').mpr h3.ge
    have d13 := (hp13.pow_dvd_iff_le_factorization hd.ne').mpr h13.ge
    obtain ⟨u, rfl⟩ := (by decide : Nat.Coprime (3^2) (13^2)).mul_dvd_of_dvd_of_dvd d3 d13
    have hu : 0 < u := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hd
    rw [exp hu, e3] at h3
    rw [exp hu, e13] at h13
    have cop {p : ℕ} (hp : p.Prime) (he : 2 + u.factorization p = 2) :
        p.Coprime u := hp.coprime_iff_not_dvd.mpr (fun H => by
      have := hp.factorization_pos_of_dvd hu.ne' H
      omega)
    exact ⟨u, rfl, (cohen_iff ((cop hp3 h3).mul_left (cop hp13 h13))).mp h⟩
  · rintro ⟨u, rfl, h⟩
    have hu : 0 < u := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hd
    have hc := (cofactor_shape hu h).2.2.1
    have cop {p : ℕ} (hp : p.Prime) (dp : p ∣ 2*3*5*13) :
        u.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
      (hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left dp))
    refine ⟨(cohen_iff (hc.coprime_dvd_left (by decide))).mpr h, ?_, ?_⟩
    · rw [exp hu, e3, cop hp3 (by decide), add_zero]
    · rw [exp hu, e13, cop hp13 (by decide), add_zero]

/-- Every positive integer of abundancy 65/61 gives an odd perfect number
with the coprime fixed components 5, 3² and 13². -/
theorem perfect_of_cofactor {u : ℕ} (hu : 0 < u) (h : 61 * sigma 1 u = 65*u) :
    Odd (5*(3^2*13^2*u)) ∧ (5*(3^2*13^2*u)).Perfect ∧ ¬5 ∣ 3^2*13^2*u := by
  have hc := (cofactor_shape hu h).2.2.1.coprime_dvd_left (by decide : 3*13 ∣ 2*3*5*13)
  exact (weiner_iff (by positivity)).mp ((cohen_iff hc).mpr h)

set_option maxHeartbeats 1500000 in
/-- At the exact component 61⁴ the remaining cofactor has Cohen's ratio
2950753/2815321. The equation is stated with factored coefficients. -/
theorem sixty_one_fourth_iff {t : ℕ} (hc : ¬61 ∣ t) :
    61 * sigma 1 (61^4*t) = 65*(61^4*t) ↔
      (131*21491) * sigma 1 t = (13*61^3)*t := by
  have hs : sigma 1 (61^4) = 5*131*21491 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61)]
    norm_num [Finset.sum_range_succ]
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((by decide : Nat.Prime 61).coprime_iff_not_dvd.mpr hc).pow_left 4), hs]
  omega

theorem residual_forced_primes {t : ℕ}
    (h : (131*21491) * sigma 1 t = (13*61^3)*t) : 131 ∣ t ∧ 21491 ∣ t := by
  have hd : 131*21491 ∣ (13*61^3)*t := ⟨_, h.symm⟩
  have ht := (by decide : Nat.Coprime (131*21491) (13*61^3)).dvd_of_dvd_mul_left hd
  exact ⟨(dvd_mul_right 131 21491).trans ht, (dvd_mul_left 21491 131).trans ht⟩

end OddPerfect.FiveThirdsCofactor
