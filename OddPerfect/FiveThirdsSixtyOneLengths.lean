module

public import OddPerfect.FiveThirdsCofactor
import OddPerfect.IndexSieveCore
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality

/-!
# The 61-component with unrestricted exponent

BRANCH_MAP: A1

Closure: Forced geometric-sum factors exclude every 61-component length divisible
by 11, 17, 23, 29, 35, 41 or 47. The exponent is four or at least 52.

In Cohen's cofactor equation, suppose 61 is the only base one modulo three.
Every other component then contributes one modulo three to the divisor sum.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private theorem length_excludes_output {v d q : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65 * v) (hres : ∀ p ∈ v.primeFactors, p % 3 = 1 → p = 61)
    (hd : 0 < d) (hq : q.Prime) (hq3 : q % 3 = 1) (hn : q ≠ 61) (hc : ¬q ∣ 65)
    (hout : q ∣ sigma 1 (61^(d-1))) : ¬d ∣ v.factorization 61 + 1 := by
  intro hlen
  have hp61 : Nat.Prime 61 := by decide
  obtain ⟨_, _, _, h61⟩ := FiveThirdsCofactor.cofactor_shape hv h
  have hm := Nat.mem_primeFactors.mpr ⟨hp61, h61, hv.ne'⟩
  have hcpt : sigma 1 (61 ^ v.factorization 61) ∣ sigma 1 v := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hv.ne']
    exact dvd_prod_of_mem _ hm
  have hsig := hout.trans ((sigma_dvd_of_length_dvd hp61 hd hlen).trans hcpt)
  have hqv := (hq.dvd_mul.mp (show q ∣ 65 * v from h ▸ dvd_mul_of_dvd_right hsig 61)).resolve_left hc
  exact hn (hres q (Nat.mem_primeFactors.mpr ⟨hq, hqv, hv.ne'⟩) hq3)

/-- Factors of the length-eleven and length-seventeen sums force the distinct
primes 199 and 103, respectively, both one modulo three. -/
theorem sixty_one_length_exclusions {v : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65 * v)
    (hres : ∀ p ∈ v.primeFactors, p % 3 = 1 → p = 61) :
    (¬11 ∣ v.factorization 61 + 1) ∧ (¬17 ∣ v.factorization 61 + 1) := by
  have hp : Nat.Prime 61 := by decide
  constructor
  · apply length_excludes_output (q := 199) hv h hres (by decide) (by norm_num)
      (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]
    decide
  · apply length_excludes_output (q := 103) hv h hres (by decide) (by norm_num)
      (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]
    decide

/-- Lucas certificates for the large output of the length-23 geometric sum. -/
private theorem length_twenty_three_output_prime : Nat.Prime 40957844886377442763169709027626155549 := by
  primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2,3,23,29,3559,829281685451,577934605760319281]},
    .lucas {root := 3, primeFactors := [2,3,593]},
    .lucas {root := 2, primeFactors := [2,5,16585633709]},
    .lucas {root := 3, primeFactors := [2,5,11,167,641,997,6153559]},
    .lucas {root := 2, primeFactors := [2,7,592344061]},
    .lucas {root := 22, primeFactors := [2,3,17,23,43,61]},
    .lucas {root := 14, primeFactors := [2,3,5,7,11,128213]},
    .lucas {root := 2, primeFactors := [2,7,19,241]}])

/-- Each indicated length divisor forces a prime congruent to one modulo three
outside {13,61}. The input length itself may be arbitrarily large. -/
theorem sixty_one_further_length_exclusions {v s : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65 * v)
    (hres : ∀ p ∈ v.primeFactors, p % 3 = 1 → p = 61)
    (hs : s ∈ ([23, 29, 35, 41, 47] : List ℕ)) : ¬s ∣ v.factorization 61 + 1 := by
  have hp : Nat.Prime 61 := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · apply length_excludes_output (q := 40957844886377442763169709027626155549) hv h hres
      (by decide) length_twenty_three_output_prime (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]; decide
  · apply length_excludes_output (q := 12703) hv h hres (by decide) (by norm_num)
      (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]; decide
  · apply length_excludes_output (q := 78541) hv h hres (by decide) (by norm_num)
      (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]; decide
  · apply length_excludes_output (q := 5413) hv h hres (by decide) (by norm_num)
      (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]; decide
  · apply length_excludes_output (q := 283) hv h hres (by decide) (by norm_num)
      (by decide) (by decide) (by decide)
    rw [sigma_one_apply_prime_pow hp]; decide

private theorem component_two_mod_three {p e : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2)
    (he : Even e) : sigma 1 (p^e) ≡ 1 [MOD 3] := by
  have hz : (p : ZMod 3) = -1 :=
    ((ZMod.natCast_eq_natCast_iff p 2 3).mpr hp2).trans (by decide)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [sigma_one_apply_prime_pow hp]
  simp only [Nat.cast_sum, Nat.cast_pow, hz, Nat.cast_one, neg_one_geom_sum,
    ite_eq_right (Nat.not_even_iff_odd.mpr he.add_one)]

/-- The exponent of 61 is four modulo six throughout the two-prime residue
family, with no upper bound on the exponents or number of other primes. -/
theorem sixty_one_exponent_mod_six {v : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65 * v)
    (hres : ∀ p ∈ v.primeFactors, p % 3 = 1 → p = 61) : v.factorization 61 % 6 = 4 := by
  obtain ⟨_, hsq, hc, h61⟩ := FiveThirdsCofactor.cofactor_shape hv h
  have hp : Nat.Prime 61 := by decide
  have hm := Nat.mem_primeFactors.mpr ⟨hp, h61, hv.ne'⟩
  have h3v := Nat.prime_three.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (by decide : 3 ∣ 2*3*5*13))
  have hmod : v % 3 = 1 := by
    obtain ⟨x,hx⟩ := hsq
    have hnv : v % 3 ≠ 0 := fun hz => h3v (Nat.dvd_of_mod_eq_zero hz)
    rw [hx, Nat.mul_mod] at hnv ⊢
    rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with hm | hm | hm <;>
      rw [hm] at hnv ⊢
    exact (hnv rfl).elim
  let f (p : ℕ) := sigma 1 (p ^ v.factorization p)
  have hrest : (∏ p ∈ v.primeFactors.erase 61, f p) ≡ 1 [MOD 3] := by
    apply Nat.ModEq.prod_one
    intro p hpm
    obtain ⟨hne,hpv⟩ := mem_erase.mp hpm
    have hpr := Nat.prime_of_mem_primeFactors hpv
    have hp0 : p % 3 ≠ 0 := fun hm => h3v ((Nat.dvd_of_mod_eq_zero hm).trans (Nat.dvd_of_mem_primeFactors hpv))
    have hp1 : p % 3 ≠ 1 := fun hm => hne (hres p hpv hm)
    exact component_two_mod_three hpr (by omega) (Nat.isSquare_iff_even_factorization.mp hsq p hpr)
  have hs : sigma 1 v ≡ v.factorization 61 + 1 [MOD 3] := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hv.ne']
    change (∏ p ∈ v.primeFactors, f p) ≡ _ [MOD 3]
    rw [← mul_prod_erase _ _ hm]
    simpa using (sigma_modEq_of_one hp (by decide : 61 ≡ 1 [MOD 3]) (v.factorization 61)).mul hrest
  have he := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq 61 hp)
  change sigma 1 v % 3 = (v.factorization 61 + 1) % 3 at hs
  omega

/-- The exact fourth power and the exponents at least 52 exhaust the possible
61-components on the two-prime branch. -/
theorem sixty_one_exponent_four_or_ge_fifty_two {v : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65 * v)
    (hres : ∀ p ∈ v.primeFactors, p % 3 = 1 → p = 61) :
    v.factorization 61 = 4 ∨ 52 ≤ v.factorization 61 := by
  have hm := sixty_one_exponent_mod_six hv h hres
  obtain ⟨h11,h17⟩ := sixty_one_length_exclusions hv h hres
  have cut := fun s hs => @sixty_one_further_length_exclusions v s hv h hres hs
  have h23 := cut 23 (by decide)
  have h29 := cut 29 (by decide)
  have h35 := cut 35 (by decide)
  have h41 := cut 41 (by decide)
  have h47 := cut 47 (by decide)
  by_cases hlarge : 52 ≤ v.factorization 61
  · exact Or.inr hlarge
  · left
    let i : Fin 52 := ⟨v.factorization 61, by omega⟩
    have cases : ∀ j : Fin 52, j.val % 6 = 4 →
        j.val = 4 ∨ j.val = 10 ∨ j.val = 16 ∨ j.val = 22 ∨
        j.val = 28 ∨ j.val = 34 ∨ j.val = 40 ∨ j.val = 46 := by decide +kernel
    rcases cases i hm with H | H | H | H | H | H | H | H
    · exact H
    all_goals dsimp [i] at H; simp [H] at *


end OddPerfect.FiveThirds
