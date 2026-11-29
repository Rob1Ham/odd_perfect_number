module

public import OddPerfect.FiveThirdsIntervalThree
public import OddPerfect.FiveThirdsSmallSupport
public import OddPerfect.FiveThirdsIntervalInput
public import OddPerfect.FiveThirdsSupportCount

/-!
# Transferring the residual interval exclusions to a 5/3 witness

BRANCH_MAP: A1.
Closure: once an actual large prime is reserved, the sorted list and its
exponents satisfy the hypotheses of the finite interval exclusion.
-/
public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- At most three free bases cannot attain the required index. -/
theorem residual_card_ge_seven {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) : 7 ≤ u.primeFactors.card := by
  by_contra! hsmall
  obtain ⟨P,hP,hbig⟩ := residual_large_prime_of_card_le_nine hu hsq h hs (by omega)
  have hlen := freeBases_length hu h hP (show 21491<P by omega)
  obtain ⟨lo,hi⟩ := freeBases_product_bounds hu hsq h hs hP (by decide) hbig
  exact large_prime_interval_three (u.factorization ·) (freeBases_sorted u P)
    (freeBases_admissible hu hsq h hs) lo hi (by omega)

/-- In the exact fourth-power case the original odd perfect number has at least eleven distinct primes. -/
theorem five_thirds_fourth_card_ge_eleven {d : ℕ} (hd : 0<d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (he : d.factorization 61=4) :
    11 ≤ (5*d).primeFactors.card := by
  obtain ⟨u,hu,hsq,hb,hs,_,hk⟩ := five_thirds_fourth_support_card hd h hc he
  have := residual_card_ge_seven hu.ne' hsq hb hs
  omega

end OddPerfect.FiveThirds
