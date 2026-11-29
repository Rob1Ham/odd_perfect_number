module

public import OddPerfect.FiveThirdsIntervalInput
import Mathlib.Tactic.NormNum.Prime

/-!
# The exponent at 257 in the exact fourth-power case

BRANCH_MAP: A1.
Closure: rule out every exact-four candidate containing 257 and at most fourteen
distinct prime divisors. Each admissible exponent below 22 produces a forbidden
prime divisor of an actual component sum.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

theorem residual_257_exponent_ge_twenty_two {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q % 3 = 2)
    (hd : 257 ∣ u) : 22 ≤ u.factorization 257 := by
  have h257 : Nat.Prime 257 := by norm_num
  have hp := Nat.mem_primeFactors.mpr ⟨h257, hd, hu⟩
  have even := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq 257 h257)
  have positive := h257.factorization_pos_of_dvd hu hd
  have length := three_not_dvd_residual_length hu h hs hp
  have reject {e q : ℕ} (he : u.factorization 257 = e) (hq : q.Prime)
      (hnum : q ≠ 13 ∧ q ≠ 61) (bad : q < 29 ∨ q % 3 = 1)
      (hout : q ∣ ∑ i ∈ range (e + 1), 257 ^ i) : False := by
    have no := residual_no_forbidden_output hu h hs
      (fun _ hz => residual_prime_ge_twenty_nine hu h hz) hp hq hnum.1 hnum.2 bad
    rw [he, sigma_one_apply_prime_pow h257] at no
    exact no hout
  by_contra! small
  have opts : u.factorization 257 = 4 ∨ u.factorization 257 = 6 ∨ u.factorization 257 = 10 ∨
      u.factorization 257 = 12 ∨ u.factorization 257 = 16 ∨ u.factorization 257 = 18 := by omega
  rcases opts with e | e | e | e | e | e
  · exact reject e (by decide : Nat.Prime 11) (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 160174771) (by decide) (by decide) (by decide)
  · exact reject e (by decide : Nat.Prime 23) (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 1327) (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 115057) (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 1238383) (by decide) (by decide) (by decide)

end OddPerfect.FiveThirds
