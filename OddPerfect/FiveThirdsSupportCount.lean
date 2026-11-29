module

public import OddPerfect.FiveThirdsReduction
public import OddPerfect.FiveThirdsReturnBudget
import Mathlib.Tactic.NormNum.Prime

/-!
# Recovering the number of prime factors in the putative odd perfect number

BRANCH_MAP: A1.
Closure: a verified residual cardinality exclusion transfers through the
exact cofactor decomposition to the original odd perfect number.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- The four fixed primes occur separately from every prime of the residual cofactor. -/
theorem five_thirds_fourth_support_card {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (he : d.factorization 61=4) :
    ∃ u : ℕ, 0 < u ∧ IsSquare u ∧ ResidualBalance u ∧ (∀ p ∈ u.primeFactors, p%3=2) ∧
      d = 3^2*13^2*61^4*u ∧ (5*d).primeFactors.card = u.primeFactors.card+4 := by
  obtain ⟨u,hu,hpos,_ho,hsq,hbal,hs,h13,h61⟩ := five_thirds_residual_of_sixty_one_fourth hd h hc he
  refine ⟨u,hpos,hsq,hbal,hs,hu,?_⟩
  let A : Finset ℕ := {3,5,13,61}
  have hbase : (5*(3^2*13^2*61^4) : ℕ).primeFactors = A := by
    have h3 : Nat.Prime 3 := by decide
    have h5 : Nat.Prime 5 := by decide
    have h13' : Nat.Prime 13 := by decide
    have h61' : Nat.Prime 61 := by decide
    rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
      Nat.primeFactors_pow _ (by decide : 2 ≠ 0),Nat.primeFactors_pow _ (by decide : 4 ≠ 0),
      h3.primeFactors,h5.primeFactors,h13'.primeFactors,h61'.primeFactors]
    ext p; simp [A]; tauto
  have dis : Disjoint A u.primeFactors := by
    apply disjoint_left.mpr
    intro p hp hm
    have hpu := Nat.dvd_of_mem_primeFactors hm
    have hpd : p ∣ d := hu ▸ hpu.trans (dvd_mul_left _ _)
    have h3 := hs p hm
    have h5 := (FiveThirdsCofactor.witness_shape hd h).2.2.2.1
    simp only [A, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · contradiction
    · exact h5 hpd
    · exact h13 hpu
    · exact h61 hpu
  rw [hu, ← Nat.mul_assoc 5, Nat.primeFactors_mul (by decide) hpos.ne', hbase,
    card_union_of_disjoint dis]
  have : A.card=4 := by decide
  omega

end OddPerfect.FiveThirds
