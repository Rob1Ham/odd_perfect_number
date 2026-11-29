module

public import OddPerfect.FermatEuler
import all OddPerfect.FermatEuler

/-!
# Counting ordinary suppliers of a Fermat prime

BRANCH_MAP: A1, A_GT1.
Closure: rule out every exact-four candidate containing 257 and at most fourteen distinct prime divisors.
Nielsen's Lemmas 5–6 in *Odd perfect numbers have at least nine distinct
prime factors* give the valuation and distinct-order arguments. Here the
Euler component may be present as long as it supplies no copy of the prime.
-/

public section
namespace OddPerfect
open ArithmeticFunction Finset

/-- If every odd-exponent component avoids the Fermat prime q in its divisor
sum, only the ordinary primes one modulo q supply it. Each needs distinct
targets other than itself for successive powers of q in its length. -/
theorem fermat_exponent_le_ordinary_pairs {N q k : ℕ} (hN : N.Perfect)
    (hq : q.Prime) (hqo : Odd q) (hk : q-1 = 2^k)
    (hskip : ∀ p ∈ N.primeFactors, Odd (N.factorization p) →
      ¬ q ∣ sigma 1 (p^N.factorization p)) :
    N.factorization q ≤ (oneModSupport N q).card * ((oneModSupport N q).card - 1) := by
  classical
  let S := oneModSupport N q
  have total : N.factorization q = ∑ p ∈ S, (N.factorization p+1).factorization q := by
    rw [factorization_eq_sum_sigma_factorizations hN hqo hq]
    change (∑ p ∈ N.primeFactors, _) = ∑ p ∈ N.primeFactors.filter _, _
    rw [sum_filter]
    apply sum_congr rfl
    intro p hpN
    have hp := Nat.prime_of_mem_primeFactors hpN
    split_ifs with hpq
    · exact sigma_factorization_of_dvd_pred hq hqo hp hpq
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have he : Even (N.factorization p) := by
        by_contra hn
        exact hskip p hpN (Nat.not_even_iff_odd.mp hn) hd
      have hone := cast_eq_one_of_fermat_sigma hp hq hk he hd
      have hc := (ZMod.natCast_eq_natCast_iff p 1 q).mp (by simpa using hone)
      exact hpq ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm)
  rw [total]
  change (∑ p ∈ S, _) ≤ S.card * (S.card-1)
  simpa only [nsmul_eq_mul, Nat.cast_id] using S.sum_le_card_nsmul
    (fun p => (N.factorization p+1).factorization q) (S.card-1) (fun p hp => by
      have hrow := length_valuation_le_oneModEdges hN hq hqo (mem_filter.mp hp).1
      exact (hrow.trans (card_filter_le ..)).trans_eq (card_erase_of_mem hp))

end OddPerfect
