module

public import OddPerfect.FiveThirds65537Exponent
public import OddPerfect.FiveThirds257Abundancy
public import OddPerfect.FiveThirdsSupportCount
import Mathlib.Tactic.NormNum.Prime

/-!
# Fifteen prime divisors in the presence of 65537

BRANCH_MAP: A1.
Closure: rule out every exact-four candidate containing 65537 and at most fourteen
distinct prime divisors. The six primes one modulo 65537 are all at least 65538.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem residual_65537_eleven {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q % 3 = 2)
    (hd : 65537 ∣ u) : 11 ≤ u.primeFactors.card := by
  apply residual_card_ge_eleven_of_six_targets (cap := primeAbundancyLimit 65538 ^ 6)
    hu h (by norm_num : Nat.Prime 65537) hd (residual_65537_six hu hsq h hs hd) (by decide)
  · simp only [mem_insert, mem_singleton]
    rintro p (rfl | rfl | rfl) <;> decide
  · intro T hT six
    calc
      T.prod primeAbundancyLimit ≤ ∏ _ ∈ T, primeAbundancyLimit 65538 := by
        apply prod_le_prod₀
        · exact fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · intro p hp
          obtain ⟨hpU, hm⟩ := mem_filter.mp (hT hp)
          have gt := (Nat.prime_of_mem_primeFactors hpU).one_lt
          exact primeAbundancyLimit_antitone (by decide) (by omega)
      _ = _ := by rw [prod_const, six]
  · decide +kernel

/-- This holds at every exponent of the prime 65537 allowed by the residual equation. -/
theorem five_thirds_fourth_card_ge_fifteen_of_65537 {d : ℕ} (hd : 0 < d)
    (h : 3 * sigma 1 d = 5 * d) (hc : (d.primeFactors.filter (fun p => p % 3 = 1)).card ≤ 2)
    (he : d.factorization 61 = 4) (h65537 : 65537 ∣ d) : 15 ≤ (5*d).primeFactors.card := by
  obtain ⟨u, hu, hsq, bal, support, eqn, card⟩ := five_thirds_fourth_support_card hd h hc he
  rw [eqn] at h65537
  have prime : Nat.Prime 65537 := by norm_num
  have hfixed : ¬65537 ∣ 3^2*13^2*61^4 := by decide
  have hdiv : 65537 ∣ u := (prime.dvd_mul.mp h65537).resolve_left hfixed
  rw [card]
  exact Nat.add_le_add_right (residual_65537_eleven hu.ne' hsq bal support hdiv) 4

end OddPerfect.FiveThirds
