module

public import OddPerfect.FiveThirdsCofactor
public import OddPerfect.FiveThirdsTwoPrimes
public import OddPerfect.FiveThirdsSuppliers

/-!
# From an exact 5/3 witness to Cohen's residual equation

BRANCH_MAP: A1

Closure: Reduce every positive 5/3 witness with at most two primes 1 mod 3 and exact exponent four at 61 to a residual positive odd square u with balance, support ∀q∈u.primeFactors,q%3=2, ¬13∣u ∧ ¬61∣u and d=3²*13²*61⁴*u.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction FiveThirdsCofactor

/-- Removing the three exact prime powers leaves an odd square to which both
the residual component-length and supplier theorems apply. -/
theorem five_thirds_residual_of_sixty_one_fourth {d : ℕ} (hd : 0 < d)
    (h : 3 * sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p % 3 = 1)).card ≤ 2)
    (he : d.factorization 61 = 4) :
    ∃ u : ℕ, d = 3^2*13^2*61^4*u ∧ 0 < u ∧ Odd u ∧ IsSquare u ∧
      131*21491*sigma 1 u = 13*61^3*u ∧
      (∀ q ∈ u.primeFactors, q % 3 = 2) ∧ ¬13 ∣ u ∧ ¬61 ∣ u := by
  have hp : Nat.Prime 61 := by decide
  have h61 := (hp.dvd_iff_one_le_factorization hd.ne').mpr (by omega)
  obtain ⟨ho, hs, _⟩ := witness_shape hd h
  obtain ⟨h3, h13, hpair⟩ := five_thirds_components_of_sixty_one ho hs h hc h61
  obtain ⟨v, hv, hbal⟩ := (cohen_exact_components_iff hd).mp ⟨h, h3, h13⟩
  have hvpos : 0 < v := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hv
    omega
  have ev : v.factorization 61 = 4 := by
    rwa [hv, Nat.factorization_mul (by decide) hvpos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬61 ∣ 3^2*13^2), zero_add] at he
  let u := ordCompl[61] v
  have hu : 0 < u := Nat.ordCompl_pos 61 hvpos.ne'
  have hun : ¬61 ∣ u := Nat.not_dvd_ordCompl hp hvpos.ne'
  have huv : u ∣ v := Nat.ordCompl_dvd v 61
  have vu : v = 61^4*u := by
    simpa [u, ← ev] using (Nat.ordProj_mul_ordCompl_eq_self v 61).symm
  obtain ⟨hvo, hvs, hcop, _⟩ := cofactor_shape hvpos hbal
  have hsu : IsSquare u := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p hprime
    change Even ((ordCompl[61] v).factorization p)
    rw [Nat.factorization_ordCompl]
    by_cases heq : p = 61
    · simp [heq]
    · simpa [Finsupp.erase_ne heq] using Nat.isSquare_iff_even_factorization.mp hvs p hprime
  have avoid {p : ℕ} (hprime : p.Prime) (hdp : p ∣ 2*3*5*13) : ¬p ∣ u :=
    fun hpu => hprime.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left hdp) (hpu.trans huv)
  have hu13 := avoid (by decide : Nat.Prime 13) (by decide)
  have hu3 := avoid Nat.prime_three (by decide)
  refine ⟨u, by simp only [hv, vu, Nat.mul_assoc], hu, hvo.of_dvd_nat huv, hsu,
    (sixty_one_fourth_iff hun).mp (vu ▸ hbal), ?_, hu13, hun⟩
  intro q hq
  have hqu := Nat.dvd_of_mem_primeFactors hq
  have hdq : q ∣ d := hv ▸ (hqu.trans huv).trans (dvd_mul_left v _)
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hq0 : q % 3 ≠ 0 := by
    intro hz
    exact hu3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqprime).mp
      (Nat.dvd_of_mod_eq_zero hz)) ▸ hqu)
  have hq1 : q % 3 ≠ 1 := by
    intro h1
    have hf : q ∈ d.primeFactors.filter (fun p => p % 3 = 1) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqprime, hdq, hd.ne'⟩, h1⟩
    rw [hpair] at hf
    rcases (show q = 13 ∨ q = 61 by simpa using hf) with rfl | rfl
    · exact hu13 hqu
    · exact hun hqu
  omega

/-- Reattaching the two fixed components preserves the required bound on
the number of primes congruent to one modulo three. -/
private theorem lift_cofactor {v : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61) :
    3 * sigma 1 (3^2*13^2*v) = 5*(3^2*13^2*v) ∧
      ((3^2*13^2*v).primeFactors.filter (fun p => p % 3 = 1)).card ≤ 2 := by
  have hcop := (cofactor_shape hv h).2.2.1.coprime_dvd_left (by decide : 3*13 ∣ 2*3*5*13)
  refine ⟨(cohen_iff hcop).mpr h, ?_⟩
  have hsub : (3^2*13^2*v).primeFactors.filter (fun p => p % 3 = 1) ⊆ {13, 61} := by
    intro p hm
    obtain ⟨hp, h1⟩ := Finset.mem_filter.mp hm
    have hprime := Nat.prime_of_mem_primeFactors hp
    rcases hprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with hfixed | hpv
    · rcases hprime.dvd_mul.mp hfixed with h3 | h13
      · have := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp (hprime.dvd_of_dvd_pow h3)
        omega
      · have he := (Nat.prime_dvd_prime_iff_eq hprime (by decide : Nat.Prime 13)).mp
          (hprime.dvd_of_dvd_pow h13)
        simp [he]
    · simp [hs p (Nat.mem_primeFactors.mpr ⟨hprime, hpv, hv.ne'⟩) h1]
  exact (Finset.card_le_card hsub).trans (by decide)

/-- Cohen's 65/61 equation, with 61 as the only possible prime divisor
congruent to one modulo three, is equivalent to the full two-prime branch. -/
theorem two_prime_witness_iff_cofactor :
    (∃ d : ℕ, 0 < d ∧ 3 * sigma 1 d = 5*d ∧
      (d.primeFactors.filter (fun p => p % 3 = 1)).card ≤ 2) ↔
    ∃ v : ℕ, 0 < v ∧ 61 * sigma 1 v = 65*v ∧
      ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61 := by
  constructor
  · rintro ⟨d, hd, h, hc⟩
    obtain ⟨ho, hs, _⟩ := witness_shape hd h
    obtain ⟨h3, h13, hpair⟩ := five_thirds_two_prime_components ho hs h hc
    obtain ⟨v, hv, hbal⟩ := (cohen_exact_components_iff hd).mp ⟨h, h3, h13⟩
    have hvpos : 0 < v := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hv
      omega
    refine ⟨v, hvpos, hbal, ?_⟩
    intro q hq h1
    have hdq : q ∣ d := hv ▸ (Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_left v _)
    have hf : q ∈ d.primeFactors.filter (fun p => p % 3 = 1) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hdq, hd.ne'⟩, h1⟩
    rw [hpair] at hf
    rcases (show q = 13 ∨ q = 61 by simpa using hf) with rfl | he
    · exact False.elim (((by decide : Nat.Prime 13).coprime_iff_not_dvd.mp
        ((cofactor_shape hvpos hbal).2.2.1.coprime_dvd_left (by decide : 13 ∣ 2*3*5*13)))
        (Nat.dvd_of_mem_primeFactors hq))
    · exact he
  · rintro ⟨v, hv, h, hs⟩
    exact ⟨3^2*13^2*v, by positivity, lift_cofactor hv h hs⟩

/-- At exact exponent four, the residual equation and its prime support
suffice in both directions. -/
theorem two_prime_fourth_witness_iff_residual :
    (∃ d : ℕ, 0 < d ∧ 3 * sigma 1 d = 5*d ∧
      (d.primeFactors.filter (fun p => p % 3 = 1)).card ≤ 2 ∧ d.factorization 61 = 4) ↔
    ∃ u : ℕ, 0 < u ∧ ResidualBalance u ∧ (∀ q ∈ u.primeFactors, q % 3 = 2) := by
  constructor
  · rintro ⟨d, hd, h, hc, he⟩
    obtain ⟨u, _, hu, _, _, hb, huS, _⟩ := five_thirds_residual_of_sixty_one_fourth hd h hc he
    exact ⟨u, hu, hb, huS⟩
  · rintro ⟨u, hu, hb, hs⟩
    have hp : Nat.Prime 61 := by decide
    have h61 : ¬61 ∣ u := by
      intro hd
      have := hs 61 (Nat.mem_primeFactors.mpr ⟨hp, hd, hu.ne'⟩)
      omega
    have hbal := (sixty_one_fourth_iff h61).mpr hb
    have hv : 0 < 61^4*u := by positivity
    have hvS : ∀ q ∈ (61^4*u).primeFactors, q % 3 = 1 → q = 61 := by
      intro q hq h1
      have hprime := Nat.prime_of_mem_primeFactors hq
      rcases hprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hpow | hqu
      · exact (Nat.prime_dvd_prime_iff_eq hprime hp).mp (hprime.dvd_of_dvd_pow hpow)
      · have := hs q (Nat.mem_primeFactors.mpr ⟨hprime, hqu, hu.ne'⟩)
        omega
    obtain ⟨hw, hc⟩ := lift_cofactor hv hbal hvS
    refine ⟨3^2*13^2*(61^4*u), by positivity, hw, hc, ?_⟩
    rw [Nat.factorization_mul (by decide) hv.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬61 ∣ 3^2*13^2), zero_add,
      Nat.factorization_mul (by decide) hu.ne', Finsupp.add_apply, Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd h61, add_zero]

end OddPerfect.FiveThirds
