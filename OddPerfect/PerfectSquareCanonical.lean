module

public import OddPerfect.PerfectSquareCompletion
public import OddPerfect.Question
import all OddPerfect.Question
import OddPerfect.Euler
import Mathlib.Data.Nat.PrimeFin

/-!
# Canonical specified parts for the odd perfect number semisearch

BRANCH_MAP: ROOT.
Closure: Encode each odd perfect number uniquely by its complete non-square-exponent part
and reduce global existence to a precise semisearch over canonical S, with no bound on S
and no conclusion on existence.

The fixed part takes the full prime powers with exponent different from two.
The complementary part is a product of distinct prime squares.
-/

public section

namespace OddPerfect.SquareTail

open Finset

/-- Product of the complete prime powers with exact exponent different from two. -/
@[expose] def fixedPart (N : ℕ) : ℕ :=
  (N.factorization.filter fun p => N.factorization p ≠ 2).prod (· ^ ·)

/-- Product of the complete prime powers with exact exponent two. -/
@[expose] def squarePart (N : ℕ) : ℕ :=
  (N.factorization.filter fun p => N.factorization p = 2).prod (· ^ ·)

private theorem selected_positive (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    0<(N.factorization.filter P).prod (· ^ ·) := by
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem fixedPart_pos (N : ℕ) : 0<fixedPart N := selected_positive N _
theorem squarePart_pos (N : ℕ) : 0<squarePart N := selected_positive N _

private theorem selected_factorization (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((N.factorization.filter P).prod (· ^ ·)).factorization = N.factorization.filter P :=
  Nat.factorization_prod_pow_eq_self fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

theorem fixedPart_valuation (N p : ℕ) :
    (fixedPart N).factorization p=if N.factorization p=2 then 0 else N.factorization p := by
  rw [fixedPart,selected_factorization,Finsupp.filter_apply]
  split <;> simp_all

theorem squarePart_valuation (N p : ℕ) :
    (squarePart N).factorization p=if N.factorization p=2 then N.factorization p else 0 := by
  rw [squarePart,selected_factorization,Finsupp.filter_apply]

theorem fixedPart_mul_squarePart {N : ℕ} (hN : N≠0) : fixedPart N*squarePart N=N := by
  rw [Nat.mul_comm]
  exact (Finsupp.prod_filter_mul_prod_filter_not (fun p => N.factorization p=2)
    N.factorization (· ^ ·)).trans (Nat.prod_factorization_pow_eq_self hN)

theorem fixedPart_coprime_squarePart (N : ℕ) : (fixedPart N).Coprime (squarePart N) := by
  apply (Nat.disjoint_primeFactors (fixedPart_pos N).ne' (squarePart_pos N).ne').mp
  apply disjoint_left.mpr
  intro p hfix htail
  have hF : (fixedPart N).factorization p≠0 := Finsupp.mem_support_iff.mp hfix
  have hT : (squarePart N).factorization p≠0 := Finsupp.mem_support_iff.mp htail
  rw [fixedPart_valuation] at hF
  rw [squarePart_valuation] at hT
  by_cases he : N.factorization p=2 <;> simp_all

theorem fixedPart_no_two (N : ℕ) (p : ℕ) : (fixedPart N).factorization p≠2 := by
  rw [fixedPart_valuation]
  split <;> omega

theorem squarePart_all_two {N p : ℕ} (hp : p∈(squarePart N).primeFactors) :
    (squarePart N).factorization p=2 := by
  have hm : (squarePart N).factorization p≠0 := Finsupp.mem_support_iff.mp hp
  rw [squarePart_valuation] at hm ⊢
  split at hm <;> simp_all

/-- The prescribed part and the returned tail are the canonical factors whenever
the prescribed part has no exponent two. -/
theorem recover_parts {S U : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hfix : ∀ p∈S.primeFactors, S.factorization p≠2)
    (htail : ∀ p∈U.primeFactors, U.factorization p=2) :
    fixedPart (S*U)=S ∧ squarePart (S*U)=U := by
  have hfixed : fixedPart (S*U)=S := by
    apply Nat.eq_of_factorization_eq (fixedPart_pos _).ne' hS.ne'
    intro p
    rw [fixedPart_valuation,Nat.factorization_mul hS.ne' hU.ne',Finsupp.add_apply]
    by_cases hm : p∈U.primeFactors
    · have hnot : p∉S.primeFactors := fun hp => disjoint_left.mp hc.disjoint_primeFactors hp hm
      have hs0 : S.factorization p=0 := Finsupp.notMem_support_iff.mp hnot
      rw [hs0,htail p hm]
      decide
    · have hu0 : U.factorization p=0 := Finsupp.notMem_support_iff.mp hm
      have hs2 : S.factorization p≠2 := by
        by_cases hp : p∈S.primeFactors
        · exact hfix p hp
        have hz : S.factorization p=0 := Finsupp.notMem_support_iff.mp hp
        omega
      rw [hu0,add_zero,ite_eq_right hs2]
  have hmul := fixedPart_mul_squarePart (Nat.mul_pos hS hU).ne'
  rw [hfixed] at hmul
  exact ⟨hfixed,Nat.eq_of_mul_eq_mul_left hS hmul⟩

/-- Euler's special prime is present in the fixed part. -/
theorem fixedPart_gt_one_of_odd_perfect {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    1<fixedPart N := by
  obtain ⟨p,hm,_,he,_⟩ := euler_exponents ho hp
  have prime := Nat.prime_of_mem_primeFactors hm
  have hpm : p∈(fixedPart N).primeFactors := Finsupp.mem_support_iff.mpr (by
    change (fixedPart N).factorization p≠0
    rw [fixedPart_valuation,ite_eq_right (by omega : N.factorization p≠2)]
    omega)
  exact prime.one_lt.trans_le (Nat.le_of_dvd (fixedPart_pos N) (Nat.dvd_of_mem_primeFactors hpm))

/-- Every odd perfect number is returned from its own canonical input. -/
theorem oddPerfectSquareCompletion_fixedPart {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    oddPerfectSquareCompletion (fixedPart N)=some (squarePart N) := by
  apply (oddPerfectSquareCompletion_eq_some_iff (fixedPart_gt_one_of_odd_perfect ho hp)).mpr
  have he := fixedPart_mul_squarePart ho.pos.ne'
  exact ⟨squarePart_pos N,fixedPart_coprime_squarePart N,fun _ h => squarePart_all_two h,by rwa [he],by rwa [he]⟩

/-- The executable partial inverse uses precisely the specified parts which
have no prime of exact exponent two. Its result is the complementary factor. -/
@[expose] def canonicalSquareCompletion (S : ℕ) : Option ℕ :=
  if 1<S ∧ ∀ p∈S.primeFactors, S.factorization p≠2 then oddPerfectSquareCompletion S else none

theorem canonicalSquareCompletion_fixedPart {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    canonicalSquareCompletion (fixedPart N)=some (squarePart N) := by
  rw [canonicalSquareCompletion,ite_eq_left ⟨fixedPart_gt_one_of_odd_perfect ho hp,
    fun p _ => fixedPart_no_two N p⟩]
  exact oddPerfectSquareCompletion_fixedPart ho hp

/-- Acceptance determines the original number and recovers the input S and
output U exactly from that number. -/
theorem canonicalSquareCompletion_eq_some_iff {S U : ℕ} :
    canonicalSquareCompletion S=some U ↔ Odd (S*U) ∧ (S*U).Perfect ∧
      fixedPart (S*U)=S ∧ squarePart (S*U)=U := by
  constructor
  · intro h
    unfold canonicalSquareCompletion at h
    split at h
    next hS =>
      obtain ⟨hu,hc,ht,ho,hp⟩ := (oddPerfectSquareCompletion_eq_some_iff hS.1).mp h
      exact ⟨ho,hp,recover_parts (by omega : 0<S) hu hc hS.2 ht⟩
    next => contradiction
  · rintro ⟨ho,hp,hS,hU⟩
    simpa only [hS,hU] using canonicalSquareCompletion_fixedPart ho hp

/-- Enumerating the natural inputs to the executable test is a semisearch for
an odd perfect number. A positive output gives the number S·U. -/
theorem existsOddPerfect_iff_canonicalSquareCompletion :
    OddPerfect.existsOddPerfect ↔ ∃ S U : ℕ, canonicalSquareCompletion S=some U := by
  unfold OddPerfect.existsOddPerfect
  constructor
  · rintro ⟨N,ho,hp⟩
    exact ⟨fixedPart N,squarePart N,canonicalSquareCompletion_fixedPart ho hp⟩
  · rintro ⟨S,U,h⟩
    obtain ⟨ho,hp,_⟩ := canonicalSquareCompletion_eq_some_iff.mp h
    exact ⟨S*U,ho,hp⟩

/-- Two accepted inputs giving the same perfect number have equal fixed
parts and equal tails. -/
theorem canonicalSquareCompletion_unique {S U T V : ℕ}
    (hS : canonicalSquareCompletion S=some U) (hT : canonicalSquareCompletion T=some V)
    (hsame : S*U=T*V) : S=T ∧ U=V := by
  obtain ⟨_,_,s,u⟩ := canonicalSquareCompletion_eq_some_iff.mp hS
  obtain ⟨_,_,t,v⟩ := canonicalSquareCompletion_eq_some_iff.mp hT
  rw [hsame] at s u
  exact ⟨s.symm.trans t,u.symm.trans v⟩

/-- Only the specified part S must be enumerated. Its square tail is computed. -/
theorem existsOddPerfect_iff_canonicalSquareCompletion_isSome :
    OddPerfect.existsOddPerfect ↔ ∃ S : ℕ, (canonicalSquareCompletion S).isSome = true := by
  simpa only [Option.isSome_iff_exists] using existsOddPerfect_iff_canonicalSquareCompletion

/-- Empty tails are accepted exactly when the canonical input itself is odd
and perfect. -/
theorem canonicalSquareCompletion_empty_tail {S : ℕ} :
    canonicalSquareCompletion S=some 1 ↔ Odd S ∧ S.Perfect ∧ fixedPart S=S ∧ squarePart S=1 := by
  simpa only [mul_one] using (canonicalSquareCompletion_eq_some_iff (S:=S) (U:=1))

/-- The two factors handle both an empty tail and the square factor in 28. -/
theorem canonical_parts_controls :
    fixedPart 7=7 ∧ squarePart 7=1 ∧ fixedPart 28=7 ∧ squarePart 28=4 := by
  decide +kernel

end OddPerfect.SquareTail
