module

public import OddPerfect.Cuts
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

/-!
# Divisibility and the Euler component 293⁵

BRANCH_MAP: A_GT1

Closure argument: this reduces the unconditional exclusion to finding one excessive valuation of the actual σ for each t.
-/

public section

namespace OddPerfect.Euler293Divisibility

open ArithmeticFunction

abbrev K : ℕ := 79 * 86143
abbrev M₀ : ℕ := 399 * K

theorem sigma_293_fifth : sigma 1 (293 ^ 5) = 2 * (399 ^ 2 * K) := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 293)]
  decide

theorem squarefree_M₀ : Squarefree M₀ := by
  change Squarefree ((3 * 7 * 19) * (79 * 86143) : ℕ)
  apply (Nat.squarefree_mul (by decide)).mpr
  constructor
  · apply (Nat.squarefree_mul (by decide)).mpr
    exact ⟨(Nat.squarefree_mul (by decide : Nat.Coprime 3 7)).mpr
      ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 7).prime.squarefree⟩,
      (by norm_num : Nat.Prime 19).prime.squarefree⟩
  · apply (Nat.squarefree_mul (by decide)).mpr
    exact ⟨(by norm_num : Nat.Prime 79).prime.squarefree, (by norm_num : Nat.Prime 86143).prime.squarefree⟩

private theorem component_sigma {m : ℕ} (hq : ¬293 ∣ m) :
    sigma 1 (293 ^ 5 * m ^ 2) = (2 * (399 ^ 2 * K)) * sigma 1 (m ^ 2) := by
  have hcop := (((by norm_num : Nat.Prime 293).coprime_iff_not_dvd.mpr hq).pow_left 5).pow_right 2
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_293_fifth]

/-- Every perfect number with this exact Euler component has M₀ dividing
the root of its square part. -/
theorem root_dvd_of_perfect {m : ℕ} (hq : ¬293 ∣ m) (h : (293 ^ 5 * m ^ 2).Perfect) :
    M₀ ∣ m := by
  have hs := (sigma_one_apply _).trans ((Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h)
  rw [component_sigma hq, Nat.mul_assoc] at hs
  have he : (399 ^ 2 * K) * sigma 1 (m ^ 2) = 293 ^ 5 * m ^ 2 :=
    Nat.mul_left_cancel (by decide : 0 < 2) hs
  have hB : 399 ^ 2 * K ∣ m ^ 2 :=
    (by decide : Nat.Coprime (399 ^ 2 * K) (293^5)).dvd_of_dvd_mul_left ⟨_, he.symm⟩
  exact (squarefree_M₀.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ((show M₀ ∣ 399 ^ 2 * K by exact ⟨399, by decide⟩).trans hB)

/-- Since σ(n)>n for n>1, its only possible multiple equal to 2n is itself. -/
theorem perfect_iff_sigma_dvd {n : ℕ} (hn : 1 < n) : n.Perfect ↔ sigma 1 n ∣ 2 * n := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by omega : 0 < n), ← sigma_one_apply]
  constructor
  · exact fun h => h ▸ dvd_refl _
  · rintro ⟨k, hk⟩
    have hs := self_lt_sigma_of_one_lt hn
    have hk1 : k = 1 := by
      cases k with
      | zero => simp at hk; omega
      | succ j =>
        by_contra h
        have hbig := Nat.mul_le_mul_left (sigma 1 n) (show 2 ≤ j + 1 by omega)
        omega
    simpa [hk1] using hk.symm

private theorem normalization_identity (t : ℕ) :
    2 * (293 ^ 5 * (M₀ * t) ^ 2) =
      (2 * (399 ^ 2 * K)) * (293 ^ 5 * K * t ^ 2) := by
  unfold M₀
  ring

/-- The original divisor-sum equation after exact cancellation. -/
theorem normalized_perfect_iff_eq {t : ℕ} (ht : 0 < t) (hq : ¬293 ∣ M₀ * t) :
    (293 ^ 5 * (M₀ * t) ^ 2).Perfect ↔
      sigma 1 ((M₀ * t) ^ 2) = 293 ^ 5 * K * t ^ 2 := by
  have hM : 0 < M₀ := by decide
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by positivity), ← sigma_one_apply,
    component_sigma hq, normalization_identity]
  exact ⟨Nat.mul_left_cancel (by decide), congrArg _⟩

/-- Proper divisors of the target cannot be attained either. -/
theorem normalized_perfect_iff_dvd {t : ℕ} (ht : 0 < t) (hq : ¬293 ∣ M₀ * t) :
    (293 ^ 5 * (M₀ * t) ^ 2).Perfect ↔
      sigma 1 ((M₀ * t) ^ 2) ∣ 293 ^ 5 * K * t ^ 2 := by
  have hm : 0 < M₀ * t := Nat.mul_pos (by decide) ht
  have hsq : 0 < (M₀ * t) ^ 2 := pow_pos hm 2
  have hn := Nat.mul_le_mul_left (293 ^ 5) hsq
  simp only [Nat.mul_one] at hn
  rw [perfect_iff_sigma_dvd (by omega), component_sigma hq, normalization_identity]
  exact Nat.mul_dvd_mul_iff_left (by decide)

/-- Divisibility fails exactly when the actual numerator has a larger
valuation than the denominator at some prime. -/
theorem not_dvd_iff_prime_surplus {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬a ∣ b ↔ ∃ p : ℕ, p.Prime ∧ b.factorization p < a.factorization p := by
  rw [← Nat.factorization_le_iff_dvd ha hb]
  constructor
  · intro h
    by_contra! hbad
    apply h
    intro p
    by_cases hp : p.Prime
    · exact hbad p hp
    · rw [(Nat.factorization_eq_zero_iff a p).mpr (Or.inl hp)]
      exact Nat.zero_le _
  · rintro ⟨p, _, hp⟩ h
    exact (Nat.not_lt_of_ge (h p)) hp

theorem normalized_not_perfect_iff_prime_surplus {t : ℕ} (ht : 0 < t) (hq : ¬293 ∣ M₀ * t) :
    ¬(293 ^ 5 * (M₀ * t) ^ 2).Perfect ↔ ∃ p : ℕ, p.Prime ∧
      (293 ^ 5 * K * t ^ 2).factorization p < (sigma 1 ((M₀ * t) ^ 2)).factorization p := by
  rw [normalized_perfect_iff_dvd ht hq]
  have hM := Nat.mul_le_mul_left M₀ (show 1 ≤ t by omega)
  rw [Nat.mul_one] at hM
  have hs := self_lt_sigma_of_one_lt (a := (M₀ * t) ^ 2) (by
    have hlarge : 1 < M₀ * t := lt_of_lt_of_le (by decide : 1 < M₀) hM
    nlinarith)
  exact not_dvd_iff_prime_surplus (by omega) (by unfold K; positivity)

/-- Unconditional exclusion of this Euler component is equivalent to a
prime surplus for every admissible t, with no exponent or prime cutoff. -/
theorem exclusion_iff_all_prime_surplus :
    (∀ m : ℕ, Odd m → ¬293 ∣ m → ¬(293 ^ 5 * m ^ 2).Perfect) ↔
    ∀ t : ℕ, Odd t → ¬293 ∣ t → ∃ p : ℕ, p.Prime ∧
      (293 ^ 5 * K * t ^ 2).factorization p < (sigma 1 ((M₀ * t) ^ 2)).factorization p := by
  have hp : Nat.Prime 293 := by norm_num
  have hroot : ¬293 ∣ M₀ := by decide
  constructor
  · intro h t ht hq
    have hprod : ¬293 ∣ M₀ * t := fun hd => (hp.dvd_mul.mp hd).elim hroot hq
    exact (normalized_not_perfect_iff_prime_surplus ht.pos hprod).mp
      (h _ (Nat.odd_mul.mpr ⟨by decide, ht⟩) hprod)
  · intro h m hm hq hn
    obtain ⟨t, rfl⟩ := root_dvd_of_perfect hq hn
    have ht := (Nat.odd_mul.mp hm).2
    have hqt : ¬293 ∣ t := fun hd => hq (dvd_mul_of_dvd_right hd _)
    exact (normalized_not_perfect_iff_prime_surplus ht.pos hq).mpr (h t ht hqt) hn

end OddPerfect.Euler293Divisibility
