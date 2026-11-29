module

public import OddPerfect.PerfectSquareCompletion
import Mathlib.Tactic.NormNum

/-!
# A modulus for the exact-five square-tail test

BRANCH_MAP: A1. Closure argument: A single numerical modulus excludes the
entire exact-five candidate family in which 3, 13 and 61 must occur to
exponent two whenever present. Other primes and their exponents are free.
-/

public section
namespace OddPerfect.SquareTail
open Finset ArithmeticFunction

/-- At this modulus a candidate must contain 3, 13 and 61 in succession, then
its divisor sum is divisible by 27 while twice the candidate is not. -/
theorem exact_five_square_chain_modulus {N : ℕ} (hn : 0<N) (five : N.factorization 5=1)
    (three : 3∣N → N.factorization 3=2) (thirteen : 13∣N → N.factorization 13=2)
    (sixtyOne : 61∣N → N.factorization 61=2) :
    ¬sigma 1 N ≡ 2*N [MOD 21411] := by
  intro congr
  let f (p : ℕ) := sigma 1 (p^N.factorization p)
  have product : sigma 1 N = ∏ p ∈ N.primeFactors, f p :=
    (isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hn.ne'
  have member {p : ℕ} (pos : 0<N.factorization p) : p∈N.primeFactors :=
    Finsupp.mem_support_iff.mpr pos.ne'
  have step {p r : ℕ} (hp : p∈N.primeFactors) (hr : r.Coprime 2)
      (div : r∣21411) (out : r∣f p) : r∣N := by
    have total : r∣sigma 1 N := product ▸ out.trans (dvd_prod_of_mem _ hp)
    exact hr.dvd_of_dvd_mul_left ((congr.dvd_iff div).mp total)
  have m5 : 5∈N.primeFactors := member (by omega)
  have f5 : f 5=6 := by
    change sigma 1 (5^N.factorization 5)=6
    rw [five,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have e3 := three (step m5 (by decide) (by decide) (f5 ▸ (by decide : 3∣6)))
  have f3 : f 3=13 := by
    change sigma 1 (3^N.factorization 3)=13
    rw [e3,sigma_one_apply_prime_pow Nat.prime_three]
    decide
  have e13 := thirteen (step (member (by omega : 0<N.factorization 3))
    (by decide) (by decide) (f3 ▸ (by decide : 13∣13)))
  have f13 : f 13=183 := by
    change sigma 1 (13^N.factorization 13)=183
    rw [e13,sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
    decide
  have e61 := sixtyOne (step (member (by omega : 0<N.factorization 13))
    (by decide) (by decide) (f13 ▸ (by decide : 61∣183)))
  have f61 : f 61=3783 := by
    change sigma 1 (61^N.factorization 61)=3783
    rw [e61,sigma_one_apply_prime_pow (by decide : Nat.Prime 61)]
    decide
  have sub : ({5,13,61}:Finset ℕ) ⊆ N.primeFactors := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact m5
    · exact member (by omega)
    · exact member (by omega)
  have d27 : 27∣sigma 1 N := by
    rw [product]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ f sub)
    simp [f5,f13,f61]
  have final : 27∣N := (by decide : Nat.Coprime 27 2).dvd_of_dvd_mul_left
    ((congr.dvd_iff (by decide : 27∣21411)).mp d27)
  have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne' (k:=3)).mp final
  omega

end OddPerfect.SquareTail
