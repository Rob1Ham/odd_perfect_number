module

public import OddPerfect.SupportSieve
import all OddPerfect.SupportSieve
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.DivMod

/-!
# A deficient integer with twelve distinct prime factors

BRANCH_MAP: A1, construction control. This example lies within 10⁻⁶²
of the perfect abundancy index. The actual divisor sum is computed by
multiplicativity at the displayed certified prime powers. The component
sum at 41 is coprime to the entire available product 65v.
-/
public section
namespace OddPerfect.FiveThirds.TwelveConstruction
open Finset ArithmeticFunction

set_option maxRecDepth 20000
set_option exponentiation.threshold 20000

/-- Prime powers in the cofactor `v`. -/
@[expose] def cofactorFactors : Finset (ℕ × ℕ) :=
  {(41,16), (61,2026), (53,10), (311,12), (44111,12), (100000007,12),
    (854156861,10), (56655030989170847,12), (403232648240633410620738305227901,10)}

@[expose] def cofactor : ℕ := ∏ t ∈ cofactorFactors, t.1^t.2
@[expose] def candidate : ℕ := 5*3^2*13^2*cofactor
@[expose] def components := insert (3,2) (insert (5,1) (insert (13,2) cofactorFactors))

private theorem component_prime {t : ℕ × ℕ} (ht : t ∈ components) : t.1.Prime := by
  simp only [components,cofactorFactors,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · change Nat.Prime 44111
    primality (cert := .witnesses [
      .lucas {root := 7, primeFactors := [2, 5, 11, 401]},
      .lucas {root := 3, primeFactors := [2, 5]}])
  · change Nat.Prime 100000007
    primality (cert := .witnesses [
      .lucas {root := 5, primeFactors := [2, 491, 101833]},
      .lucas {root := 5, primeFactors := [2, 3, 4243]},
      .lucas {root := 2, primeFactors := [2, 3, 7, 101]},
      .lucas {root := 2, primeFactors := [2, 5]},
      .lucas {root := 2, primeFactors := [2, 5, 7]}])
  · change Nat.Prime 854156861
    primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 5, 2161, 19763]},
      .lucas {root := 2, primeFactors := [2, 41, 241]},
      .lucas {root := 7, primeFactors := [2, 3, 5]},
      .lucas {root := 23, primeFactors := [2, 3, 5]}])
  · change Nat.Prime 56655030989170847
    primality (cert := .witnesses [
      .lucas {root := 5, primeFactors := [2, 28327515494585423]},
      .lucas {root := 5, primeFactors := [2, 17, 89, 9361373263247]},
      .lucas {root := 5, primeFactors := [2, 127, 160373, 229813]},
      .lucas {root := 7, primeFactors := [2, 3, 11, 1741]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 29]},
      .lucas {root := 2, primeFactors := [2, 40093]},
      .lucas {root := 2, primeFactors := [2, 3, 13, 257]},
      .lucas {root := 3, primeFactors := [2]},
      .lucas {root := 3, primeFactors := [2, 3, 7]}])
  · change Nat.Prime 403232648240633410620738305227901
    primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 5, 211, 563, 33944142183515309035106303]},
      .lucas {root := 5, primeFactors := [2, 89, 4441, 42940199954351951599]},
      .lucas {root := 6, primeFactors := [2, 3, 149, 157, 305933398554781]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 566543330657]},
      .lucas {root := 3, primeFactors := [2, 41, 1867, 231289]},
      .lucas {root := 13, primeFactors := [2, 3, 23, 419]},
      .lucas {root := 2, primeFactors := [2, 11, 19]},
      .lucas {root := 2, primeFactors := [2, 3, 311]},
      .lucas {root := 17, primeFactors := [2, 5, 31]},
      .lucas {root := 5, primeFactors := [2, 3, 13]},
      .lucas {root := 2, primeFactors := [2, 37]},
      .lucas {root := 21, primeFactors := [2, 3, 5, 37]},
      .lucas {root := 2, primeFactors := [2, 281]},
      .lucas {root := 3, primeFactors := [2, 5, 7]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 7]}])

private theorem as_product : candidate = ∏ t ∈ components, t.1^t.2 := by decide +kernel

/-- The full divisor sum expressed in the certified prime powers. -/
theorem candidate_sigma : sigma 1 candidate = ∏ t ∈ components, SupportSieve.geomValue t.1 (t.2+1) := by
  have cop : ∀ a ∈ components, ∀ b ∈ components, a ≠ b → a.1.Coprime b.1 := by decide +kernel
  rw [as_product,isMultiplicative_sigma.map_prod _ _ (fun i hi j hj ne => (cop i hi j hj ne).pow _ _)]
  exact prod_congr rfl (fun t mem => (SupportSieve.geomValue_eq (component_prime mem) t.2).symm)

/-- The size is exactly 14,823 binary digits and exceeds 10⁴⁴⁰⁰. -/
theorem candidate_size : 2^14822 ≤ candidate ∧ candidate < 2^14823 ∧ 10^4400 < candidate := by
  decide +kernel

/-- The complete set of prime divisors is the twelve displayed bases. -/
theorem candidate_prime_support : candidate.primeFactors = components.image Prod.fst := by
  have ep : ∀ t ∈ components, 0 < t.2 := by decide +kernel
  have hn : candidate ≠ 0 := by decide +kernel
  ext q
  constructor
  · intro qm
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp qm
    rw [as_product] at qd
    obtain ⟨t,tm,dv⟩ := (qp.prime.dvd_finsetProd_iff _).mp qd
    exact mem_image.mpr ⟨t,tm,((Nat.prime_dvd_prime_iff_eq qp (component_prime tm)).mp
      (qp.dvd_of_dvd_pow dv)).symm⟩
  · intro mem
    obtain ⟨t,tm,rfl⟩ := mem_image.mp mem
    refine Nat.mem_primeFactors.mpr ⟨component_prime tm,?_,hn⟩
    rw [as_product]
    exact (dvd_pow_self t.1 (ep t tm).ne').trans (dvd_prod_of_mem _ tm)

theorem candidate_has_twelve_primes : candidate.primeFactors.card = 12 := by
  rw [candidate_prime_support]
  decide +kernel

/-- Exact integer bounds for the positive deficiency, with no rounding. -/
theorem candidate_deficit : sigma 1 candidate < 2*candidate ∧
    candidate < (2*candidate - sigma 1 candidate)*10^63 ∧
    (2*candidate - sigma 1 candidate)*10^62 < candidate := by
  rw [candidate_sigma]
  decide +kernel

/-- The deficit divided by N is strictly between 10⁻⁶³ and 10⁻⁶². -/
theorem candidate_relative_deficit :
    1/(10:ℚ)^63 < ((2*candidate-sigma 1 candidate:ℕ):ℚ)/candidate ∧
      ((2*candidate-sigma 1 candidate:ℕ):ℚ)/candidate < 1/(10:ℚ)^62 := by
  have pos : 0<(candidate:ℚ) := by exact_mod_cast (by decide +kernel : 0<candidate)
  obtain ⟨_,lower,upper⟩ := candidate_deficit
  constructor
  · apply (div_lt_div_iff₀ (by norm_num) pos).mpr
    rw [one_mul]
    exact_mod_cast lower
  · apply (div_lt_div_iff₀ pos (by norm_num)).mpr
    rw [one_mul]
    exact_mod_cast upper

/-- The component at 41 has no prime factor available in `65 * cofactor`. -/
theorem forty_one_component_coprime : sigma 1 (41^16) = 65353006687519380705093457 ∧
    (sigma 1 (41^16)).gcd (65*cofactor) = 1 := by
  rw [←SupportSieve.geomValue_eq (by decide : Nat.Prime 41) 16]
  decide +kernel

end OddPerfect.FiveThirds.TwelveConstruction
