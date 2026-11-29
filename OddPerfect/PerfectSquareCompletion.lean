module

public import OddPerfect.SquareCompletion
public import OddPerfect.PerfectSquareTailBound

/-!
# Deciding whether a fixed part admits an odd perfect square-tail completion

BRANCH_MAP: ROOT. A positive deficient target determines a finite component
allowance for every product of distinct prime squares attaining it. For any
fixed S > 1 this decides whether S times a coprime square tail is odd perfect.
-/

public section

namespace OddPerfect.SquareTail

open ArithmeticFunction

/-- Decide whether a product of distinct prime squares attains a prescribed
deficient ratio a/b. The numerator and denominator may have common factors. -/
@[expose] def squareIndexCompletion (a b : ℕ) : Option ℕ :=
  squareCompletion ((a : ℚ)/b) (b.primeFactors.card + a.factorization 3 + 3)

private theorem index_balance_iff {a b U : ℕ} (hb : 0<b) (hU : 0<U) :
    U.abundancyIndex = (a : ℚ)/b ↔ b*sigma 1 U = a*U := by
  rw [Nat.abundancyIndex, ←sigma_one_apply, div_eq_div_iff
    (by exact_mod_cast hU.ne') (by exact_mod_cast hb.ne'), mul_comm (sigma 1 U : ℚ)]
  exact_mod_cast Iff.rfl

/-- The generic decision is complete without a component count or size bound. -/
theorem squareIndexCompletion_eq_some_iff {a b U : ℕ} (ha : 0<a) (hb : 0<b) (hlt : a<2*b) :
    squareIndexCompletion a b=some U ↔ 0<U ∧ U.abundancyIndex=(a : ℚ)/b ∧
      (∀ p∈U.primeFactors, U.factorization p=2) := by
  have hq : (a : ℚ)/b<2 := (div_lt_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast hlt)
  rw [squareIndexCompletion, squareCompletion_eq_some_iff hq]
  constructor
  · rintro ⟨hU,hi,hs,_⟩
    exact ⟨hU,hi,hs⟩
  · rintro ⟨hU,hi,hs⟩
    exact ⟨hU,hi,hs,primeFactors_card_le_of_balance ha hb hU ((index_balance_iff hb hU).mp hi) hs⟩

/-- A negative answer excludes every product of distinct prime squares with that index. -/
theorem squareIndexCompletion_eq_none_iff {a b : ℕ} (ha : 0<a) (hb : 0<b) (hlt : a<2*b) :
    squareIndexCompletion a b=none ↔ ¬∃ U : ℕ, 0<U ∧ U.abundancyIndex=(a : ℚ)/b ∧
      (∀ p∈U.primeFactors, U.factorization p=2) := by
  simp only [←squareIndexCompletion_eq_some_iff ha hb hlt]
  cases squareIndexCompletion a b <;> simp

/-- Compute the divisor sum from the prime-power factorization of a positive prefix. -/
@[expose] def squarePrefixSigma (S : ℕ) : ℕ :=
  ∏ p ∈ S.primeFactors, ∑ i ∈ Finset.range (S.factorization p+1), p^i

theorem squarePrefixSigma_eq {S : ℕ} (hS : 0<S) : squarePrefixSigma S=sigma 1 S := by
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hS.ne']
  apply Finset.prod_congr rfl
  intro p hp
  exact (sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)).symm

/-- The square tail completing a nontrivial specified part to a perfect number,
when the unique possible tail is coprime to that part. -/
@[expose] def perfectSquareCompletion (S : ℕ) : Option ℕ :=
  (squareIndexCompletion (2*S) (squarePrefixSigma S)).filter fun U => S.Coprime U

/-- The square tail completing a nontrivial specified part to an odd perfect number. -/
@[expose] def oddPerfectSquareCompletion (S : ℕ) : Option ℕ :=
  (perfectSquareCompletion S).filter fun U => (S*U)%2=1

/-- A positive output gives true perfectness. Every coprime square tail making
S times U perfect is returned. -/
theorem perfectSquareCompletion_eq_some_iff {S U : ℕ} (hS : 1<S) :
    perfectSquareCompletion S=some U ↔ 0<U ∧ S.Coprime U ∧
      (∀ p∈U.primeFactors, U.factorization p=2) ∧ (S*U).Perfect := by
  have hs0 : 0<S := by omega
  have hz := sigma_pos 1 _ hs0.ne'
  have hlt := Nat.mul_lt_mul_of_pos_left (self_lt_sigma_of_one_lt hS) (by decide : 0<2)
  rw [perfectSquareCompletion, Option.filter_eq_some_iff, decide_eq_true_iff,
    squarePrefixSigma_eq hs0, squareIndexCompletion_eq_some_iff (Nat.mul_pos (by decide) hs0) hz hlt]
  have bal {u : ℕ} (hu : 0<u) (hc : S.Coprime u) :
      u.abundancyIndex = ((2*S : ℕ) : ℚ)/(sigma 1 S : ℕ) ↔ (S*u).Perfect := by
    rw [index_balance_iff hz hu, ←isMultiplicative_sigma.map_mul_of_coprime hc,
      Nat.mul_assoc, sigma_one_apply, Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos hs0 hu)]
  constructor
  · rintro ⟨⟨hu,hi,hs⟩,hc⟩
    exact ⟨hu,hc,hs,(bal hu hc).mp hi⟩
  · rintro ⟨hu,hc,hs,hp⟩
    exact ⟨⟨hu,(bal hu hc).mpr hp,hs⟩,hc⟩

/-- Exact criterion for an odd perfect completion, for every specified part S>1. -/
theorem oddPerfectSquareCompletion_eq_some_iff {S U : ℕ} (hS : 1<S) :
    oddPerfectSquareCompletion S=some U ↔ 0<U ∧ S.Coprime U ∧
      (∀ p∈U.primeFactors, U.factorization p=2) ∧ Odd (S*U) ∧ (S*U).Perfect := by
  rw [oddPerfectSquareCompletion, Option.filter_eq_some_iff, decide_eq_true_iff,
    perfectSquareCompletion_eq_some_iff hS, Nat.odd_iff]
  tauto

/-- Failure excludes every coprime square tail, including the empty tail. -/
theorem oddPerfectSquareCompletion_eq_none_iff {S : ℕ} (hS : 1<S) :
    oddPerfectSquareCompletion S=none ↔ ¬∃ U : ℕ, 0<U ∧ S.Coprime U ∧
      (∀ p∈U.primeFactors, U.factorization p=2) ∧ Odd (S*U) ∧ (S*U).Perfect := by
  simp only [←oddPerfectSquareCompletion_eq_some_iff hS]
  cases oddPerfectSquareCompletion S <;> simp

/-- The even perfect number 28 is obtained with prefix 7 and tail 4. The
oddness test rejects it; the complete perfect prefix 28 returns the empty tail. -/
theorem perfectSquareCompletion_controls :
    perfectSquareCompletion 7=some 4 ∧ oddPerfectSquareCompletion 7=none ∧
      perfectSquareCompletion 28=some 1 := by
  decide +kernel

end OddPerfect.SquareTail
