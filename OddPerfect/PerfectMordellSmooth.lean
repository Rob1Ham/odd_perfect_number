module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed prime divisors of a quadratic value and integral points on Mordell curves

BRANCH_MAP: ROOT. Reduce finiteness at fixed numbers of high and split-square
primes to finiteness on each fixed Mordell curve, without a uniform bound over
coefficients.

For a fixed finite set of possible prime divisors, remove cubes from the prime
factorization of x²+x+1. The remaining factor c ranges over finitely many
positive integers. The associated point has coordinates 4cy and 4c(2x+1).
-/

public section
namespace OddPerfect
open Finset

/-- Removing cubes gives a positive coefficient bounded using only the
permitted prime divisors. Extra composite elements or zero in T have no effect. -/
theorem cube_decomposition_of_primeFactors_subset {n : ℕ} (hn : 0<n)
    (T : Finset ℕ) (support : n.primeFactors ⊆ T) :
    ∃ c y : ℕ, 0<c ∧ c ≤ ∏ r ∈ T.filter Nat.Prime, r^2 ∧ n=c*y^3 := by
  let c := ∏ r ∈ n.primeFactors, r^(n.factorization r%3)
  let y := ∏ r ∈ n.primeFactors, r^(n.factorization r/3)
  have cp : 0<c := prod_pos fun r hr => pow_pos (Nat.prime_of_mem_primeFactors hr).pos _
  have inT : n.primeFactors ⊆ T.filter Nat.Prime :=
    fun r hr => mem_filter.mpr ⟨support hr,Nat.prime_of_mem_primeFactors hr⟩
  refine ⟨c,y,cp,?_,?_⟩
  · calc c ≤ ∏ r ∈ n.primeFactors, r^2 := by
           apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
           intro r hr
           exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos
             (show n.factorization r%3 ≤ 2 by omega)
         _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ inT (fun _ _ => Nat.zero_le _)
           (fun r hr _ => Nat.one_le_pow _ _ (mem_filter.mp hr).2.pos)
  · calc n = ∏ r ∈ n.primeFactors, r^(n.factorization r) :=
          Nat.prod_primeFactors_pow_factorization hn.ne'
         _ = ∏ r ∈ n.primeFactors, (r^(n.factorization r%3))*(r^(n.factorization r/3))^3 := by
           apply prod_congr rfl
           intro r _
           rw [← pow_mul, ← pow_add]
           congr 1
           omega
         _ = c*y^3 := by simp only [c,y,prod_mul_distrib,prod_pow]

/-- Assuming only a separate ordinate bound for each individual Mordell curve,
a fixed finite set T of allowed prime divisors yields finitely many natural
inputs x with x²+x+1 supported on T. -/
theorem quadratic_sources_finite_of_mordell
    (curves : ∀ c : ℕ, 0<c → ∃ D : ℕ, ∀ X Y : ℕ, Y^2+48*c^2=X^3 → Y≤D)
    (T : Finset ℕ) :
    ∃ F : Finset ℕ, ∀ x : ℕ, (x^2+x+1).primeFactors ⊆ T → x∈F := by
  classical
  let cap := ∏ r ∈ T.filter Nat.Prime, r^2
  let region (c : ℕ) : Finset ℕ :=
    if hc : 0<c then range ((curves c hc).choose + 1) else ∅
  refine ⟨(Icc 1 cap).biUnion region,?_⟩
  intro x support
  obtain ⟨c,y,cp,cc,eq⟩ := cube_decomposition_of_primeFactors_subset (by positivity) T support
  have point : (4*c*(2*x+1))^2+48*c^2=(4*c*y)^3 := by
    calc _ = 64*c^2*(x^2+x+1) := by ring
         _ = _ := by rw [eq]; ring
  have ordinate := (curves c cp).choose_spec _ _ point
  have xle : x ≤ 4*c*(2*x+1) :=
    (show x≤2*x+1 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  apply mem_biUnion.mpr
  refine ⟨c,mem_Icc.mpr ⟨cp,cc⟩,?_⟩
  simpa [region,cp] using (Nat.lt_succ_of_le (xle.trans ordinate))

end OddPerfect
