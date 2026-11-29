module

public import OddPerfect.FiveThirdsReduction
import all OddPerfect.FiveThirdsTwoPrimes
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime

/-!
# Goto and Ohno's two factorizations of thirteenth cyclotomic values

BRANCH_MAP: A1. For a 5/3 witness with at most two prime factors one
modulo three, an exponent length divisible by 13 at 47 or 83 would
force another such prime. The total number of prime factors is unrestricted.

Both input factorizations are given in §3.3 of Takeshi Goto and Yasuo Ohno,
*Odd perfect numbers have a prime factor exceeding 10^8*, extended version.
https://www.ma.noda.tus.ac.jp/u/tg/perfect/perfect.pdf
-/
public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- The full value of the thirteenth cyclotomic polynomial at 47. -/
theorem goto_ohno_phi_thirteen_at_47 :
    ∑ i ∈ range 13, (47:ℕ)^i = 53 * 2237 * 14050609 * 71265169 := by decide +kernel

/-- The full value of the thirteenth cyclotomic polynomial at 83. -/
theorem goto_ohno_phi_thirteen_at_83 :
    ∑ i ∈ range 13, (83:ℕ)^i = 1249 * 1396513 * 1423319 * 43580447 := by decide +kernel

/-- All eight factors displayed in the two identities are prime. -/
theorem goto_ohno_thirteen_factors_prime {q : ℕ}
    (mem : q ∈ [53,2237,14050609,71265169,1249,1396513,1423319,43580447]) : q.Prime := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · primality (cert := .witnesses [
      .lucas {root := 7, primeFactors := [2, 3, 11, 13, 23, 89]}])
  · primality (cert := .witnesses [
      .lucas {root := 7, primeFactors := [2, 3, 13, 38069]},
      .lucas {root := 2, primeFactors := [2, 31, 307]},
      .lucas {root := 5, primeFactors := [2, 3, 17]}])
  · norm_num
  · primality (cert := .witnesses [
      .lucas {root := 11, primeFactors := [2, 3, 13, 373]},
      .lucas {root := 2, primeFactors := [2, 3, 31]}])
  · primality (cert := .witnesses [
      .lucas {root := 14, primeFactors := [2, 13, 4211]},
      .lucas {root := 6, primeFactors := [2, 5, 421]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 7]}])
  · primality (cert := .witnesses [
      .lucas {root := 7, primeFactors := [2, 7, 13, 23, 29, 359]},
      .lucas {root := 7, primeFactors := [2, 179]},
      .lucas {root := 2, primeFactors := [2, 89]}])

private theorem thirteen_excluded_by_factor {d p q : ℕ} (hd : 0<d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun t => t%3=1)).card ≤ 2) (pp : p.Prime) (member : p ∣ d)
    (qp : q.Prime) (large : 61<q) (residue : q%3=1) (factor : q ∣ ∑ i ∈ range 13, p^i) :
    ¬13 ∣ d.factorization p+1 := by
  intro len
  have small : q ∣ sigma 1 (p^(13-1)) := by
    rw [sigma_one_apply_prime_pow pp]
    exact factor
  have component := component_dvd_balance hd.ne' h (Nat.mem_primeFactors.mpr ⟨pp,member,hd.ne'⟩)
  have full := small.trans ((sigma_dvd_of_length_dvd pp (by decide : 0<13) len).trans component)
  have qd := (qp.dvd_mul.mp full).resolve_left (fun dv =>
    (Nat.le_of_dvd (by decide : 0<5) dv).not_gt (by omega))
  obtain ⟨odd,square,_⟩ := FiveThirdsCofactor.witness_shape hd h
  obtain ⟨_,_,pair⟩ := five_thirds_two_prime_components odd square h hc
  have forbidden : q ∈ d.primeFactors.filter (fun t => t%3=1) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qd,hd.ne'⟩,residue⟩
  rw [pair] at forbidden
  simp only [mem_insert,mem_singleton] at forbidden
  omega

/-- At 47, a length divisible by 13 forces the residue-one prime 14050609. -/
theorem five_thirds_thirteen_not_dvd_47_length {d : ℕ} (hd : 0<d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun t => t%3=1)).card ≤ 2) (member : 47 ∣ d) :
    ¬13 ∣ d.factorization 47+1 := by
  apply thirteen_excluded_by_factor (q:=14050609) hd h hc (by decide) member
    (goto_ohno_thirteen_factors_prime (by decide)) (by decide) (by decide)
  rw [goto_ohno_phi_thirteen_at_47]
  decide

/-- At 83, a length divisible by 13 forces the residue-one prime 1249. -/
theorem five_thirds_thirteen_not_dvd_83_length {d : ℕ} (hd : 0<d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun t => t%3=1)).card ≤ 2) (member : 83 ∣ d) :
    ¬13 ∣ d.factorization 83+1 := by
  apply thirteen_excluded_by_factor (q:=1249) hd h hc (by decide) member
    (goto_ohno_thirteen_factors_prime (by decide)) (by decide) (by decide)
  rw [goto_ohno_phi_thirteen_at_83]
  decide

end OddPerfect.FiveThirds
