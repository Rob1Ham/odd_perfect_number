module

public import OddPerfect.SteuerwaldFree
public import OddPerfect.IndexComponent
public import OddPerfect.ReciprocalValuation
import Mathlib.FieldTheory.Finite.Basic

/-!
# Component lengths after removing Cohen's four fixed components

BRANCH_MAP: A1.
Closure: A quadratic output coprime to the residual cofactor must divide the
known numerator. Its full finite range excludes every length divisible by three.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private theorem component_dvd_sigma {u p : ℕ} (hu : u ≠ 0) (hp : p ∈ u.primeFactors) :
    sigma 1 (p ^ u.factorization p) ∣ sigma 1 u := by
  rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu]
  exact dvd_prod_of_mem _ hp

private theorem quadratic_coprime {p u : ℕ}
    (hsupport : ∀ q ∈ u.primeFactors, q % 3 = 2) (hu : u ≠ 0) :
    (p^2 + p + 1).Coprime u := by
  apply Nat.coprime_of_dvd
  intro q hq hquad hd
  have hmod := hsupport q (Nat.mem_primeFactors.mpr ⟨hq, hd, hu⟩)
  rcases prime_dvd_sq_add_self_add_one hq hquad with rfl | h
  · norm_num at hmod
  · omega

/-- The numerator bounds the whole quadratic output, including multiplicities,
whenever the length of an actual component is divisible by three. -/
theorem quadratic_dvd_numerator {a b u p : ℕ} (hu : u ≠ 0)
    (hbalance : a * sigma 1 u = b * u)
    (hsupport : ∀ q ∈ u.primeFactors, q % 3 = 2) (hp : p ∈ u.primeFactors)
    (hlen : 3 ∣ u.factorization p + 1) : p^2 + p + 1 ∣ b := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have heval : sigma 1 (p^2) = p^2 + p + 1 := by
    rw [sigma_one_apply_prime_pow hprime]
    simp [Finset.sum_range_succ]; ring
  have hpart := (IndexComponent.sigma_dvd_of_length_dvd (e := 2) hprime hlen).trans
    (component_dvd_sigma hu hp)
  rw [heval] at hpart
  exact (quadratic_coprime hsupport hu).dvd_of_dvd_mul_right
    (hbalance ▸ dvd_mul_of_dvd_right hpart a)

set_option maxRecDepth 10000 in
private theorem quadratic_numerator_check :
    ∀ t : Fin 1718, t.val % 3 = 2 → ¬ t.val^2 + t.val + 1 ∣ 13 * 61^3 := by
  decide +kernel

/-- For the exact fourth-power branch all residual component lengths are
prime to three. No elliptic-curve catalogue is needed for this case. -/
theorem three_not_dvd_residual_length {u p : ℕ} (hu : u ≠ 0)
    (hbalance : 131 * 21491 * sigma 1 u = 13 * 61^3 * u)
    (hsupport : ∀ q ∈ u.primeFactors, q % 3 = 2) (hp : p ∈ u.primeFactors) :
    ¬ 3 ∣ u.factorization p + 1 := by
  intro hlen
  have hdiv := quadratic_dvd_numerator hu hbalance hsupport hp hlen
  have hbound := Nat.le_of_dvd (by decide : 0 < 13 * 61^3) hdiv
  have hpbound : p < 1718 := by
    by_contra! h
    have hs := Nat.pow_le_pow_left h 2
    norm_num at hs hbound
    omega
  exact quadratic_numerator_check ⟨p, hpbound⟩ (hsupport p hp) hdiv

end OddPerfect.FiveThirds
