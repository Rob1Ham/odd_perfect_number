module

public import OddPerfect.FiveThirdsSplitNear
public import OddPerfect.FiveThirdsBrunConvergence

/-!
# Testing the bounded square divisors against deficient approximations

BRANCH_MAP: ROOT. Closure argument: Exhibit deficient candidates with arbitrarily
accurate abundancy and finite congruences whose square bases all escape the
common interval required for actual perfect numbers.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

private theorem square_tail_avoids_small {S : Finset ℕ} {q B : ℕ}
    (hq : q.Prime) (small : q ≤ B) (large : ∀ r ∈ S, r.Prime ∧ B < r) :
    ¬ q ∣ squareControlTail S := by
  apply hq.coprime_iff_not_dvd.mp
  apply Nat.coprime_prod_right_iff.mpr
  intro r hr
  obtain ⟨rp, hB⟩ := large r hr
  exact (hq.coprime_iff_not_dvd.mpr (fun d => (ne_of_lt (lt_of_le_of_lt small hB))
    ((Nat.prime_dvd_prime_iff_eq hq rp).mp d))).pow_right 2

/-- Any prescribed finite collection of balance congruences and any desired
accuracy below five thirds can be realized with all exact-square primes above B. -/
theorem five_thirds_deficient_avoids_bounded_squares (D : Finset ℕ)
    (hD : ∀ m ∈ D, 0 < m) (B : ℕ) {ε : ℚ} (hε : 0 < ε) :
    ∃ d p : ℕ, Odd d ∧ IsSquare d ∧ ¬5∣d ∧ 10000<p ∧
      (d.primeFactors.filter fun r => 4≤d.factorization r)={3,p} ∧
      (∀ m ∈ D, 3*sigma 1 d ≡ 5*d [MOD m]) ∧
      5/3-ε < d.abundancyIndex ∧ d.abundancyIndex < 5/3 ∧
      ∀ q∈d.primeFactors, d.factorization q = 2 → B < q := by
  let M := ∏ r ∈ D, r
  obtain ⟨e,p,f,k,S,U,s,u,odd,sq,no5,e3,ef,high,_,_,_,bal,_,_,near,under⟩ :=
    five_thirds_near_maximal_split M B (prod_pos hD) hε
  let d := 3^e*p^f*squareControlTail S*squareControlTail U
  refine ⟨d,p,odd,sq,no5,s.supplierLarge,high,?_,near,under,?_⟩
  · intro m hm
    have mm : m∣M := dvd_prod_of_mem id hm
    exact bal.of_dvd ((mm.trans (dvd_mul_left M 150)).trans (dvd_mul_right _ _))
  intro q hq v
  by_contra! small
  have qp := Nat.prime_of_mem_primeFactors hq
  have nS := square_tail_avoids_small qp small (S:=S) (fun r hr =>
    ⟨(s.split r hr).1, lt_trans (by omega : B<B+5) ((le_max_left _ _).trans_lt (s.split r hr).2.1)⟩)
  have nU := square_tail_avoids_small qp small (S:=U) (fun r hr =>
    ⟨(u r hr).1, lt_trans (by omega : B<B+5) ((le_max_left _ _).trans_lt (u r hr).2.2.2)⟩)
  have dv := Nat.dvd_of_mem_primeFactors hq
  change q ∣ 3^e*p^f*squareControlTail S*squareControlTail U at dv
  rcases qp.dvd_mul.mp ((qp.dvd_mul.mp ((qp.dvd_mul.mp dv).resolve_right nU)).resolve_right nS) with dq|dq
  · have eq := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp (qp.dvd_of_dvd_pow dq)
    subst q
    change d.factorization 3=e at e3
    have := s.threeHigh
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq qp s.supplierPrime).mp (qp.dvd_of_dvd_pow dq)
    subst q
    change d.factorization p=f at ef
    have := s.supplierHigh
    omega

/-- A single interval distinguishes the perfect family from arbitrarily close
deficient squares meeting every member of a prescribed finite list of balances. -/
theorem five_thirds_bounded_squares_and_controls :
    ∃ B : ℕ,
      (∀ N : ℕ, Odd N → N.Perfect → N.factorization 5=1 →
        (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2 →
        1252≤(N.primeFactors.filter fun q => 1000<q ∧ q≤B ∧ N.factorization q=2).card) ∧
      ∀ (D : Finset ℕ), (∀ m∈D, 0<m) → ∀ ε : ℚ, 0<ε →
        ∃ d p : ℕ, Odd d ∧ IsSquare d ∧ ¬5∣d ∧ 10000<p ∧
          (d.primeFactors.filter fun r => 4≤d.factorization r)={3,p} ∧
          (∀ m∈D, 3*sigma 1 d ≡ 5*d [MOD m]) ∧
          5/3-ε < d.abundancyIndex ∧ d.abundancyIndex < 5/3 ∧
          ∀ q∈d.primeFactors, d.factorization q=2 → B<q := by
  obtain ⟨B, bound⟩ := exists_bounded_square_divisors_two_high
  exact ⟨B,bound,fun D hD _ε hε => five_thirds_deficient_avoids_bounded_squares D hD B hε⟩

end OddPerfect.FiveThirds
