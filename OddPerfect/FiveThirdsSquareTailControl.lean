module

public import OddPerfect.SpoofAbundancy
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring

/-!
# Adjoining fresh prime squares in the residue class minus one

BRANCH_MAP: ROOT. Exact square extensions preserve the modular balance and all
old exponents. Their abundancy multiplier is the product of the individual
square indices. This is the finite algebraic step for testing any fixed
congruence and index gap in the cap-two shape.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- Product of the exact square components indexed by a finite prime set. -/
@[expose] def squareControlTail (S : Finset ℕ) : ℕ := ∏ q∈S, q^2

theorem squareControlTail_pos {S : Finset ℕ} (hp : ∀ q∈S, q.Prime) :
    0<squareControlTail S := prod_pos fun q hq => pow_pos (hp q hq).pos 2

private theorem squareControl_coprime {S : Finset ℕ} {u : ℕ}
    (hp : ∀ q∈S, q.Prime) (hf : ∀ q∈S, ¬q∣u) : u.Coprime (squareControlTail S) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact ((hp q hq).coprime_iff_not_dvd.mpr (hf q hq)).symm.pow_right 2

/-- Exact multiplicativity for the whole extension. -/
theorem squareControl_sigma {S : Finset ℕ} {u : ℕ}
    (hp : ∀ q∈S, q.Prime) (hf : ∀ q∈S, ¬q∣u) :
    sigma 1 (u*squareControlTail S)=sigma 1 u*∏ q∈S, sigma 1 (q^2) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (squareControl_coprime hp hf),squareControlTail,
    isMultiplicative_sigma.map_prod]
  intro q hq r hr ne
  exact (((Nat.coprime_primes (hp q hq) (hp r hr)).mpr ne).pow_left 2).pow_right 2

/-- The exact index increment, including an empty extension. -/
theorem squareControl_index {S : Finset ℕ} {u : ℕ}
    (hp : ∀ q∈S, q.Prime) (hf : ∀ q∈S, ¬q∣u) :
    (u*squareControlTail S).abundancyIndex =
      u.abundancyIndex*∏ q∈S, componentAbundancy q 2 := by
  have hc (q : ℕ) (hq : q∈S) : componentAbundancy q 2 =
      (sigma 1 (q^2) : ℚ)/(q:ℚ)^2 := by
    rw [componentAbundancy_eq (hp q hq).pos,sigma_one_apply_prime_pow (hp q hq)]
  rw [prod_congr rfl hc,prod_div_distrib]
  simp only [Nat.abundancyIndex,←sigma_one_apply]
  rw [squareControl_sigma hp hf]
  simp only [squareControlTail,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow]
  ring

/-- The exponent of each new prime is exactly two. At every other base the
exponent equals its old value. -/
theorem squareControl_factorization {S : Finset ℕ} {u : ℕ} (hu : 0<u)
    (hp : ∀ q∈S, q.Prime) (hf : ∀ q∈S, ¬q∣u) (r : ℕ) :
    (u*squareControlTail S).factorization r=if r∈S then 2 else u.factorization r := by
  have vals (q : ℕ) (hq : q∈S) : (q^2).factorization r=if q=r then 2 else 0 := by
    rw [(hp q hq).factorization_pow,Finsupp.single_apply]
  rw [Nat.factorization_mul hu.ne' (squareControlTail_pos hp).ne',Finsupp.add_apply,
    squareControlTail,Nat.factorization_prod_apply (fun q hq => pow_ne_zero 2 (hp q hq).ne_zero),
    sum_congr rfl vals,sum_ite_eq']
  by_cases hm : r∈S
  · simp [hm,Nat.factorization_eq_zero_of_not_dvd (hf r hm)]
  · simp [hm]

/-- The set of distinct prime fourth-power divisors is preserved. -/
theorem squareControl_highs {S : Finset ℕ} {u : ℕ} (hu : 0<u)
    (hp : ∀ q∈S, q.Prime) (hf : ∀ q∈S, ¬q∣u) :
    ((u*squareControlTail S).primeFactors.filter fun r => 4≤(u*squareControlTail S).factorization r) =
      (u.primeFactors.filter fun r => 4≤u.factorization r) := by
  ext r
  simp only [mem_filter,←Nat.support_factorization,Finsupp.mem_support_iff,
    squareControl_factorization hu hp hf]
  by_cases hm : r∈S
  · simp [hm,Nat.factorization_eq_zero_of_not_dvd (hf r hm)]
  · simp [hm]

/-- Both the number and its sum of divisors retain their individual residues. -/
theorem squareControl_residues {S : Finset ℕ} {u m : ℕ}
    (hp : ∀ q∈S, q.Prime) (hf : ∀ q∈S, ¬q∣u) (hr : ∀ q∈S, (q:ZMod m) = -1) :
    ((u*squareControlTail S : ℕ) : ZMod m) = u ∧
      ((sigma 1 (u*squareControlTail S) : ℕ) : ZMod m) = sigma 1 u := by
  have hnum : (∏ q∈S, (q:ZMod m)^2)=1 := prod_eq_one fun q hq => by rw [hr q hq]; ring
  have hsum : (∏ q∈S, ((sigma 1 (q^2) : ℕ) : ZMod m))=1 := by
    apply prod_eq_one
    intro q hq
    rw [sigma_one_apply_prime_pow (hp q hq)]
    simp [sum_range_succ,hr q hq]
  rw [squareControl_sigma hp hf]
  simp only [squareControlTail,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,
    hnum,hsum,mul_one,and_self]

/-- Exact square extension preserves the five-thirds balance congruence. -/
theorem squareControl_balance {S : Finset ℕ} {u m : ℕ}
    (hp : ∀ q∈S, q.Prime) (hf : ∀ q∈S, ¬q∣u) (hr : ∀ q∈S, (q:ZMod m) = -1)
    (hbal : (3 : ZMod m)*(sigma 1 u : ℕ)=5*u) :
    (3 : ZMod m)*(sigma 1 (u*squareControlTail S) : ℕ)=5*((u*squareControlTail S : ℕ) : ZMod m) := by
  obtain ⟨num,sig⟩ := squareControl_residues hp hf hr
  rwa [num,sig]

end OddPerfect.FiveThirds
