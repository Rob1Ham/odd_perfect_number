module

public import OddPerfect.FiveThirdsReturnBudget
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime

/-!
# Short lengths at the forced prime 21491

BRANCH_MAP: A1.
Closure: eliminate all exponents strictly between 30 and 52 in the forced
21491-component by four forbidden prime divisors of geometric sums.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem prime_length_43_output : Nat.Prime 111011389274226241 := by
  primality (cert := .witnesses [
    .lucas {root := 14, primeFactors := [2,3,5,29,43,30910682659]},
    .lucas {root := 2, primeFactors := [2,3,45341,113623]}])
    [(by norm_num : Nat.Prime 45341), (by norm_num : Nat.Prime 113623)]

/-- No multiple of these four prime lengths can occur at 21491. -/
theorem residual_return_length_exclusions {u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) :
    ∀ k ∈ ({37,41,43,47} : Finset ℕ), ¬k ∣ u.factorization 21491 + 1 := by
  have hr := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 21491),
    (FiveThirdsCofactor.residual_forced_primes h).2,hu⟩
  intro k hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact residual_forbids_order (q := 7802191) hu h hs hr (by norm_num)
      (by decide) (by decide) (by decide) (by decide)
  · exact residual_forbids_order (q := 5659) hu h hs hr (by norm_num)
      (by decide) (by decide) (by decide) (by decide)
  · exact residual_forbids_order (q := 111011389274226241) hu h hs hr prime_length_43_output
      (by decide) (by decide) (by decide) (by decide)
  · exact residual_forbids_order (q := 2539) hu h hs hr (by norm_num)
      (by decide) (by decide) (by decide) (by decide)

/-- This gap holds independently of the total number of residual primes. -/
theorem residual_return_exponent_gap {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) :
    u.factorization 21491 = 30 ∨ 52 ≤ u.factorization 21491 := by
  have hlow := residual_return_exponent_ge_thirty hu hsq h hs
  have short := (residual_forced_length_exclusions hu hsq h hs).2
  have more := residual_return_length_exclusions hu h hs
  by_contra! bad
  let L : Fin 53 := ⟨u.factorization 21491 + 1, by omega⟩
  have cover : ∀ n : Fin 53, 32 ≤ n.val →
      (∃ k ∈ ({2,3,5,7,11,13,17,19,23} : Finset ℕ), k ∣ n.val) ∨
      (∃ k ∈ ({37,41,43,47} : Finset ℕ), k ∣ n.val) := by decide +kernel
  rcases cover L (by dsimp [L]; omega) with ⟨k,hk,hd⟩ | ⟨k,hk,hd⟩
  · exact short k hk hd
  · exact more k hk hd

end OddPerfect.FiveThirds
