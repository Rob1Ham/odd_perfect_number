module

public import OddPerfect.FermatOrdinaryCount
public import OddPerfect.Euler293Length253
import all OddPerfect.FermatEuler
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime divisors one modulo 17 when the Euler component is 293⁵

BRANCH_MAP: A_GT1.
Closure: exclude every 293⁵ candidate divisible by 17 with at most one outside
prime congruent to one modulo 17. The factor 293⁵ supplies no copy of 17.
-/
public section
namespace OddPerfect.Euler293
open ArithmeticFunction Finset

/-- Every prime one modulo 17 lies outside the eight bases of the separate 3-supplier test. -/
private theorem outside_of_one_mod_seventeen {p : ℕ} (hp : p % 17 = 1) :
    p ∉ ({3,7,17,19,79,293,1093,86143} : Finset ℕ) := by
  intro mem
  simp only [mem_insert, mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

/-- The two divisors are required at any exponent of 3. -/
theorem two_outside_primes_of_seventeen {N m : ℕ} (hN : N.Perfect)
    (hf : N = 293^5*m^2) (hq : ¬293 ∣ m) (h17 : 17 ∣ N) :
    2 ≤ (N.primeFactors.filter (fun p => p % 17 = 1 ∧
      p ∉ ({3,7,17,19,79,293,1093,86143} : Finset ℕ))).card := by
  have prime : Nat.Prime 17 := by decide
  have hm : m ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  have skip : ∀ p ∈ N.primeFactors, Odd (N.factorization p) →
      ¬17 ∣ sigma 1 (p^N.factorization p) := by
    intro p hp ho
    by_cases eq : p = 293
    · subst p
      have h293 : Nat.Prime 293 := by norm_num
      have he : N.factorization 293 = 5 := by
        rw [hf, Nat.factorization_mul (by decide) (pow_ne_zero _ hm), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (fun h => hq (h293.dvd_of_dvd_pow h)),
          Nat.add_zero, Nat.factorization_pow_self h293]
      rw [he, sigma_one_apply_prime_pow h293]
      decide
    · exact False.elim ((Nat.not_even_iff_odd.mpr ho)
        (ordinary_even hf hm (Nat.prime_of_mem_primeFactors hp) eq))
  have bound := fermat_exponent_le_ordinary_pairs (k := 4) hN prime (by decide) (by decide) skip
  have pos := prime.factorization_pos_of_dvd hN.2.ne' h17
  have two : 2 ≤ (oneModSupport N 17).card := by
    by_contra! small
    have : (oneModSupport N 17).card - 1 = 0 := by omega
    rw [this, Nat.mul_zero] at bound
    omega
  refine two.trans (card_le_card ?_)
  intro p hp
  obtain ⟨hpN, hd⟩ := mem_filter.mp hp
  have hpgt := (Nat.prime_of_mem_primeFactors hpN).one_lt
  have hmod : p % 17 = 1 := by omega
  exact mem_filter.mpr ⟨hpN, hmod, outside_of_one_mod_seventeen hmod⟩

end OddPerfect.Euler293
