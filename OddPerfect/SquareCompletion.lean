module

public import OddPerfect.Cuts
public import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Rat.Lemmas

/-!
# Completing a deficient rational index with distinct prime squares

BRANCH_MAP: ROOT (constructive search).
Closure: after fixing the nonsquare components, a tail of at most k distinct
prime squares is reconstructed, or excluded, with no upper bound on its primes.
-/

public section

namespace OddPerfect.SquareTail

open ArithmeticFunction

/-- The exact index of a prime square, computed without factoring its square. -/
@[expose] def primeSquareIndex (p : ℕ) : ℚ := ((p^2+p+1 : ℕ) : ℚ) / ((p^2 : ℕ) : ℚ)

/-- Reconstruct a product of at most k distinct prime squares with index q. -/
@[expose] def squareCompletion (q : ℚ) (k : ℕ) : Option ℕ :=
  if q=1 then some 1 else
    match k with
    | 0 => none
    | k+1 =>
      if q.den=1 then none else
        let p := q.den.minFac
        (squareCompletion (q / primeSquareIndex p) k).bind fun r =>
          if p ∣ r then none else some (p^2*r)
termination_by structural k

private theorem index_one : Nat.abundancyIndex 1=1 := by simp [Nat.abundancyIndex]

private theorem index_gt_one {n : ℕ} (hn : 1<n) : 1<n.abundancyIndex := by
  have hn0 : 0<n := by omega
  rw [Nat.abundancyIndex, ←sigma_one_apply, lt_div_iff₀ (by exact_mod_cast hn0), one_mul]
  exact_mod_cast self_lt_sigma_of_one_lt hn

private theorem index_square {p : ℕ} (hp : p.Prime) : (p^2).abundancyIndex=primeSquareIndex p := by
  rw [Nat.abundancyIndex, ←sigma_one_apply, sigma_one_apply_prime_pow hp]
  simp [primeSquareIndex, Finset.sum_range_succ, add_comm, add_left_comm]

private theorem index_square_gt_one {p : ℕ} (hp : p.Prime) : 1<primeSquareIndex p := by
  rw [←index_square hp]
  exact index_gt_one (one_lt_pow₀ hp.one_lt (by decide))

private theorem index_split {p r : ℕ} (hp : p.Prime) (hfresh : ¬p ∣ r) :
    (p^2*r).abundancyIndex=primeSquareIndex p*r.abundancyIndex := by
  rw [←index_square hp]
  simp only [Nat.abundancyIndex, ←sigma_one_apply, Nat.cast_mul,
    isMultiplicative_sigma.map_mul_of_coprime ((hp.coprime_iff_not_dvd.mpr hfresh).pow_left 2)]
  ring

private theorem denominator_dvd (n : ℕ) : n.abundancyIndex.den ∣ n := by
  have hh := Rat.den_dvd (sigma 1 n : ℤ) (n : ℤ)
  rw [Rat.divInt_eq_div] at hh
  simpa only [Int.cast_natCast, Nat.abundancyIndex, ←sigma_one_apply, Int.natCast_dvd_natCast] using hh

private theorem denominator_not_one {q : ℚ} (hl : 1<q) (hu : q<2) : q.den≠1 := by
  intro hh
  have hi := (Rat.den_eq_one_iff q).mp hh
  rw [←hi] at hl hu
  have a : (1:ℤ)<q.num := by exact_mod_cast hl
  have b : q.num<(2:ℤ) := by exact_mod_cast hu
  omega

private theorem square_support {p r : ℕ} (hp : p.Prime) (hr : 0<r) :
    (p^2*r).primeFactors = insert p r.primeFactors := by
  rw [Nat.primeFactors_mul (pow_ne_zero 2 hp.ne_zero) hr.ne',
    Nat.primeFactors_prime_pow (by decide : 2≠0) hp, Finset.singleton_union]

private theorem square_card {p r : ℕ} (hp : p.Prime) (hr : 0<r) (hfresh : ¬p ∣ r) :
    (p^2*r).primeFactors.card = r.primeFactors.card+1 := by
  rw [square_support hp hr, Finset.card_insert_of_notMem]
  exact fun hm => hfresh (Nat.dvd_of_mem_primeFactors hm)

private theorem square_shape {p r : ℕ} (hp : p.Prime) (hr : 0<r) (hfresh : ¬p ∣ r) :
    (∀ v∈(p^2*r).primeFactors, (p^2*r).factorization v=2) ↔
    (∀ v∈r.primeFactors, r.factorization v=2) := by
  simp only [square_support hp hr, Finset.mem_insert, Nat.factorization_mul
    (pow_ne_zero 2 hp.ne_zero) hr.ne', hp.factorization_pow, Finsupp.add_apply]
  constructor
  · intro hh v hv
    have hvp : p≠v := fun he => hfresh (he ▸ Nat.dvd_of_mem_primeFactors hv)
    simpa [Finsupp.single_eq_of_ne hvp.symm] using hh v (Or.inr hv)
  · intro hh v hv
    rcases hv with rfl | hv
    · simp [Nat.factorization_eq_zero_of_not_dvd hfresh]
    · have hvp : p≠v := fun he => hfresh (he ▸ Nat.dvd_of_mem_primeFactors hv)
      simp [Finsupp.single_eq_of_ne hvp.symm, hh v hv]

private theorem terminal_spec {n k : ℕ} :
    some 1 = some n ↔ 0<n ∧ n.abundancyIndex=1 ∧
      (∀ p∈n.primeFactors, n.factorization p=2) ∧ n.primeFactors.card≤k := by
  constructor
  · rintro ⟨⟩
    simp [index_one]
  · rintro ⟨hn,he,-⟩
    have hle : ¬1<n := fun hn' => (index_gt_one hn').ne' he
    congr 1
    omega

/-- A deficient rational target has exactly the completions returned by this
function, over positive integers of arbitrary size. -/
theorem squareCompletion_eq_some_iff {q : ℚ} {k n : ℕ} (hq : q<2) :
    squareCompletion q k=some n ↔ 0<n ∧ n.abundancyIndex=q ∧
      (∀ p∈n.primeFactors, n.factorization p=2) ∧ n.primeFactors.card≤k := by
  induction k generalizing q n with
  | zero =>
    rw [squareCompletion]
    by_cases heq : q=1
    · subst q
      simpa only [ite_true] using (terminal_spec (k:=0) (n:=n))
    rw [ite_eq_right heq]
    constructor
    · simp
    · rintro ⟨hn,hidx,_,hc⟩
      have hempty : n.primeFactors=∅ := Finset.card_eq_zero.mp (by omega)
      have hn1 : n=1 := (Nat.primeFactors_eq_empty.mp hempty).resolve_left hn.ne'
      subst n
      exact (heq (hidx.symm.trans index_one)).elim
  | succ k ih =>
    rw [squareCompletion]
    by_cases heq : q=1
    · subst q
      simpa only [ite_true] using (terminal_spec (k:=k+1) (n:=n))
    rw [ite_eq_right heq]
    have nontriv : ∀ {m : ℕ}, 0<m → m.abundancyIndex=q → 1<m := by
      intro m hm hi
      by_contra! hle
      have : m=1 := by omega
      exact heq (hi.symm.trans (this ▸ index_one))
    by_cases hd : q.den=1
    · rw [ite_eq_left hd]
      constructor
      · simp
      · rintro ⟨hn,hi,_⟩
        exact (denominator_not_one (hi ▸ index_gt_one (nontriv hn hi)) hq hd).elim
    rw [ite_eq_right hd]
    let p := q.den.minFac
    have hp : p.Prime := Nat.minFac_prime hd
    have hj := index_square_gt_one hp
    have hj0 : 0<primeSquareIndex p := by linarith
    have hchild : q / primeSquareIndex p<2 := (div_lt_iff₀ hj0).mpr (by linarith)
    constructor
    · intro hret
      change (squareCompletion (q/primeSquareIndex p) k).bind _ = some n at hret
      cases hb : squareCompletion (q/primeSquareIndex p) k with
      | none => simp [hb] at hret
      | some r =>
        simp only [hb, Option.bind_some] at hret
        split at hret
        next => simp at hret
        next hfresh =>
          have hr := (ih hchild).mp hb
          obtain rfl := Option.some.inj hret
          refine ⟨Nat.mul_pos (pow_pos hp.pos 2) hr.1, ?_, (square_shape hp hr.1 hfresh).mpr hr.2.2.1, ?_⟩
          · rw [index_split hp hfresh, hr.2.1, mul_comm, div_mul_cancel₀ _ hj0.ne']
          · rw [square_card hp hr.1 hfresh]
            exact Nat.succ_le_succ hr.2.2.2
    · rintro ⟨hn,hidx,hshape,hcard⟩
      have hdv : p ∣ n := (Nat.minFac_dvd _).trans (hidx ▸ denominator_dvd n)
      have hmem := (Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨hp, hdv⟩
      let r := ordCompl[p] n
      have hr : 0<r := Nat.ordCompl_pos p hn.ne'
      have hfresh : ¬p ∣ r := Nat.not_dvd_ordCompl hp hn.ne'
      have hs : p^2*r=n := by
        conv_lhs => lhs; rhs; rw [←hshape p hmem]
        exact Nat.ordProj_mul_ordCompl_eq_self n p
      have hindex : r.abundancyIndex=q/primeSquareIndex p := by
        apply (eq_div_iff hj0.ne').mpr
        rw [mul_comm, ←index_split hp hfresh,hs,hidx]
      rw [←hs] at hshape hcard
      rw [square_card hp hr hfresh] at hcard
      have hrec := (ih hchild).mpr ⟨hr,hindex,(square_shape hp hr hfresh).mp hshape,by omega⟩
      change (squareCompletion (q/primeSquareIndex p) k).bind _ = some n
      rw [hrec,Option.bind_some]
      change (if p ∣ r then none else some (p^2*r))=some n
      rw [ite_eq_right hfresh,hs]

/-- Failure of the algorithm excludes the entire tail at the specified component count. -/
theorem squareCompletion_eq_none_iff {q : ℚ} {k : ℕ} (hq : q<2) :
    squareCompletion q k=none ↔ ¬∃ n : ℕ, 0<n ∧ n.abundancyIndex=q ∧
      (∀ p∈n.primeFactors, n.factorization p=2) ∧ n.primeFactors.card≤k := by
  simp only [←squareCompletion_eq_some_iff hq]
  cases squareCompletion q k <;> simp

/-- Two products of distinct prime squares attaining the same deficient index coincide,
even when no common bound on their number of components is supplied. -/
theorem deficient_prime_squares_unique {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (hi : n.abundancyIndex=m.abundancyIndex) (hu : m.abundancyIndex<2)
    (hsn : ∀ p∈n.primeFactors, n.factorization p=2)
    (hsm : ∀ p∈m.primeFactors, m.factorization p=2) : n=m := by
  let k := max n.primeFactors.card m.primeFactors.card
  have a := (squareCompletion_eq_some_iff (k:=k) hu).mpr
    ⟨hn,hi,hsn,Nat.le_max_left _ _⟩
  have b := (squareCompletion_eq_some_iff (k:=k) hu).mpr
    ⟨hm,rfl,hsm,Nat.le_max_right _ _⟩
  exact Option.some.inj (a.symm.trans b)

/-- Positive controls require three forced squares and select their primes out of order. -/
theorem squareCompletion_three_square_controls :
    squareCompletion (97/61) 3=some ((3*13*61)^2) ∧
    squareCompletion (11367971433/11142702481) 3=some ((73*283*373)^2) := by
  decide +kernel

/-- Exact exhaustion, a repeated prime, and a terminal target at zero fuel. -/
theorem squareCompletion_boundary_controls :
    squareCompletion (97/61) 2=none ∧ squareCompletion ((31/25)^2) 3=none ∧
      squareCompletion 1 0=some 1 := by
  decide +kernel

end OddPerfect.SquareTail
