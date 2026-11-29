module

public import OddPerfect.FiveThirdsReduction
import all OddPerfect.FiveThirdsTwoPrimes
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime

/-!
# Component lengths forbidden by tabulated factors of geometric sums

BRANCH_MAP: A1.
Closure: Exclude every two-residue-prime witness in which one of the fourteen tabulated lengths divides the corresponding component length.

The entries are (base, exponent length, prime divisor), from Brent's tables
of factors of powers minus one (September 2011). The arithmetic and each
witness primality are checked here. There is no restriction on the exponent
of 61 or on the number of other prime factors.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- (p, ℓ, q) records a prime q dividing the length-ℓ geometric sum at p. -/
@[expose] def tabulatedLengthFactors : List (ℕ × ℕ × ℕ) :=
  [(29, 23, 131327761273), (29, 37, 24603599107), (29, 61, 13751019673),
    (41, 19, 87423871753),
    (47, 23, 6630274723), (47, 43, 5595019993), (47, 73, 3789560233), (47, 89, 5110696663),
    (131, 17, 291092780479), (131, 29, 526164866263), (131, 37, 41743452763),
    (251, 19, 165568099843), (251, 71, 6162150493),
    (257, 79, 16259314849)]

private theorem tabulated_primes : ∀ r ∈ tabulatedLengthFactors, Nat.Prime r.2.2 := by
  simp only [tabulatedLengthFactors, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
  · primality (cert := .witnesses [
      .lucas {root := 5, primeFactors := [2, 3, 23, 83, 2866417]},
      .lucas {root := 13, primeFactors := [2, 3, 7, 19, 449]}])
  · primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 3, 37, 36942341]},
      .lucas {root := 2, primeFactors := [2, 5, 1847117]},
      .lucas {root := 2, primeFactors := [2, 163, 2833]}])
      [(by norm_num : Nat.Prime 2833)]
  · primality (cert := .witnesses [
      .lucas {root := 7, primeFactors := [2, 3, 13, 61, 722521]},
      .lucas {root := 13, primeFactors := [2, 3, 5, 223]}])
  · primality (cert := .witnesses [
      .lucas {root := 10, primeFactors := [2, 3, 7, 19, 79, 5503]}])
      [(by norm_num : Nat.Prime 5503)]
  · primality (cert := .witnesses [
      .lucas {root := 7, primeFactors := [2, 3, 23, 48045469]},
      .lucas {root := 6, primeFactors := [2, 3, 17, 47, 5011]}])
      [(by norm_num : Nat.Prime 5011)]
  · primality (cert := .witnesses [
      .lucas {root := 5, primeFactors := [2, 3, 43, 1807177]},
      .lucas {root := 23, primeFactors := [2, 3, 7, 31, 347]}])
  · primality (cert := .witnesses [
      .lucas {root := 5, primeFactors := [2, 3, 73, 720997]},
      .lucas {root := 2, primeFactors := [2, 3, 60083]}])
      [(by norm_num : Nat.Prime 60083)]
  · primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 3, 89, 127, 179, 421]}])
  · primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 3, 17, 43, 149, 445427]},
      .lucas {root := 2, primeFactors := [2, 222713]},
      .lucas {root := 5, primeFactors := [2, 7, 41, 97]}])
  · primality (cert := .witnesses [
      .lucas {root := 5, primeFactors := [2, 3, 7, 17, 19, 29, 31, 73, 197]}])
  · primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 3, 11, 37, 953, 1993]}])
      [(by norm_num : Nat.Prime 1993)]
  · primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 3, 19, 10357, 15581]}])
      [(by norm_num : Nat.Prime 10357), (by norm_num : Nat.Prime 15581)]
  · primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 3, 29, 71, 3079]}])
      [(by norm_num : Nat.Prime 3079)]
  · primality (cert := .witnesses [
      .lucas {root := 31, primeFactors := [2, 3, 7, 79, 43753]}])
      [(by norm_num : Nat.Prime 43753)]

private theorem tabulated_arithmetic : ∀ r ∈ tabulatedLengthFactors,
    r.1.Prime ∧ 0 < r.2.1 ∧ 61 < r.2.2 ∧ r.2.2 % 3 = 1 ∧
      r.2.2 ∣ ∑ i ∈ range r.2.1, r.1^i := by
  decide +kernel

/-- Each listed divisor of the exponent length would force a third
distinct prime one modulo three, regardless of the exponent at 61. -/
theorem tabulated_length_not_dvd {d p ℓ q : ℕ} (hd : 0 < d)
    (h : 3 * sigma 1 d = 5 * d)
    (hc : (d.primeFactors.filter (fun t => t % 3 = 1)).card ≤ 2)
    (hp : p ∣ d) (row : (p,ℓ,q) ∈ tabulatedLengthFactors) :
    ¬ ℓ ∣ d.factorization p + 1 := by
  intro hlen
  obtain ⟨prime,lpos,large,residue,divides⟩ := tabulated_arithmetic _ row
  change 0 < ℓ at lpos
  change 61 < q at large
  have hq : q.Prime := tabulated_primes _ row
  have hp' := Nat.mem_primeFactors.mpr ⟨prime,hp,hd.ne'⟩
  have short : q ∣ sigma 1 (p^(ℓ-1)) := by
    rw [sigma_one_apply_prime_pow prime, Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
    exact divides
  have full := (sigma_dvd_of_length_dvd prime lpos hlen).trans (component_dvd_balance hd.ne' h hp')
  have qd := (hq.dvd_mul.mp (short.trans full)).resolve_left (fun h5 => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h5
    omega)
  obtain ⟨odd,square,_⟩ := FiveThirdsCofactor.witness_shape hd h
  obtain ⟨_,_,pair⟩ := five_thirds_two_prime_components odd square h hc
  have mem : q ∈ d.primeFactors.filter (fun t => t%3=1) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,qd,hd.ne'⟩,residue⟩
  rw [pair] at mem
  simp only [mem_insert,mem_singleton] at mem
  omega

end OddPerfect.FiveThirds
