module

public import OddPerfect.FiveThirdsIntervalInput
import OddPerfect.FiveThirdsTwentyNineTrials
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime

/-!
# The first possible exponent at 251

BRANCH_MAP: A1.
Closure: Exclude candidates with at most thirteen distinct prime divisors whenever 29 divides the exponent length at 251.
The only admissible exponent below 30 surviving the local divisor tests is 28.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

set_option maxRecDepth 6000

private theorem phi13_at_251_prime : Nat.Prime 62779574892815645663533519513 := by
  primality (cert := .witnesses [
    .lucas {root := 5, primeFactors := [2,3,7,13,17,37,43,109,251,1471,1609,9601,11173]},
    .lucas {root := 5, primeFactors := [2,3,7,19]}])
    [(by norm_num : Nat.Prime 1471), (by norm_num : Nat.Prime 1609), (by norm_num : Nat.Prime 9601)]

private theorem phi17_at_251_prime : Nat.Prime 249180043038801367302733789834105034017 := by
  primality (cert := .witnesses [
    .lucas {root := 10, primeFactors := [2,3,7,17,109,251,1553,14517809,349371313,1984563001]},
    .lucas {root := 3, primeFactors := [2,907363]},
    .lucas {root := 2, primeFactors := [2,3,1867]},
    .lucas {root := 5, primeFactors := [2,3,883,8243]},
    .lucas {root := 29, primeFactors := [2,3,5,7,17,109]}])
    [(by norm_num : Nat.Prime 1553), (by norm_num : Nat.Prime 1867),
     (by norm_num : Nat.Prime 883), (by norm_num : Nat.Prime 8243)]

private theorem small_exponents_251 : ∀ e : Fin 30, 0 < e.val → e.val % 2 = 0 →
    ¬ 3 ∣ e.val + 1 → e.val ≠ 28 →
    e.val=4 ∨ e.val=6 ∨ e.val=10 ∨ e.val=12 ∨ e.val=16 ∨ e.val=18 ∨ e.val=22 ∨ e.val=24 := by
  decide +kernel

/-- At any support size, 251 is absent, occurs to exponent 28, or occurs to exponent at least 30. -/
theorem residual_251_exponent_gap {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hd : 251 ∣ u) : u.factorization 251=28 ∨ 30 ≤ u.factorization 251 := by
  have prime : Nat.Prime 251 := by norm_num
  have hp := Nat.mem_primeFactors.mpr ⟨prime,hd,hu⟩
  have even := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq 251 prime)
  have positive := prime.factorization_pos_of_dvd hu hd
  have length := three_not_dvd_residual_length hu h hs hp
  have reject {e q : ℕ} (he : u.factorization 251=e) (hq : q.Prime) (neq : q≠13 ∧ q≠61)
      (bad : q<29 ∨ q%3=1) (div : q ∣ ∑ i ∈ range (e+1),251^i) : False := by
    have no := residual_no_forbidden_output hu h hs
      (fun _ hz => residual_prime_ge_twenty_nine hu h hz) hp hq neq.1 neq.2 bad
    rw [he,sigma_one_apply_prime_pow prime] at no
    exact no div
  by_contra! small
  have options := small_exponents_251 ⟨u.factorization 251, small.2⟩ positive even length small.1
  rcases options with e|e|e|e|e|e|e|e
  · exact reject e (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)
  · have prime7 := (EightTerminal.pair_trials_29_allowed 251059142817757 (by decide)).1
    exact reject e prime7 (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 309277) (by decide) (by decide) (by decide)
  · exact reject e phi13_at_251_prime (by decide) (by decide) (by decide)
  · exact reject e phi17_at_251_prime (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 2281) (by decide) (by decide) (by decide)
  · exact reject e (by decide : Nat.Prime 139) (by decide) (by decide) (by decide)
  · exact reject e (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)

end OddPerfect.FiveThirds
