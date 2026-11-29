module

public import OddPerfect.FiveThirdsResidualRank
public import OddPerfect.FiveThirdsForkCertificate

/-!
# Ordinary primes, length factors and the support size of two-high candidates

Exclude every ordinary prime base through 1000, every exponent length at 3
with a prime factor at most 97, and every support of size at most 160, under
the two-fourth-powers cap and exact 5.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

theorem FiveThirdsSupplierChain.ordinary_above_thousand {N p : ℕ} (s : FiveThirdsSupplierChain N p) :
    ∀ q∈forkOrdinary N p,1000<q := by
  intro q hq
  obtain ⟨qm,excluded⟩ := mem_sdiff.mp hq
  simp only [mem_insert,mem_singleton,not_or] at excluded
  have qp := Nat.prime_of_mem_primeFactors qm
  have hd := Nat.dvd_of_mem_primeFactors qm
  have ge7 : 7≤q := by
    have odd := Nat.odd_iff.mp (s.odd.of_dvd_nat hd)
    have := qp.one_lt
    omega
  by_contra! small
  exact s.fork_no_prime_le_1000 qp ge7 small hd

/-- Exact 5 and at most two prime fourth powers force at least 161 distinct
prime factors. Every prime factor of the exponent length at 3 exceeds 97;
the only primes up to 1000 that can divide the candidate are 3 and 5. -/
theorem five_thirds_two_high_fork_restrictions {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) :
    161≤N.primeFactors.card ∧
    (∀ q : ℕ,q.Prime → 7≤q → q≤1000 → ¬q∣N) ∧
    (∀ l : ℕ,l.Prime → l∣N.factorization 3+1 → 101≤l) := by
  obtain ⟨p,s⟩ := exists_five_thirds_supplier_chain ho hN h5 cap
  refine ⟨s.rank_of_ordinary_above_thousand s.ordinary_above_thousand,
    fun _ hq lo hi => s.fork_no_prime_le_1000 hq lo hi,?_⟩
  intro l prime div
  have gt : 97<l := by by_contra! small; exact s.fork_no_prime_length_le_97 prime small div
  by_contra! small
  exact (by decide +kernel : ∀ k∈Icc 98 100, ¬Nat.Prime k) l (mem_Icc.mpr ⟨by omega,by omega⟩) prime

/-- Below 161 distinct prime divisors, three prime fourth powers are necessary. -/
theorem five_thirds_small_support_three_high {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (bound : N.primeFactors.card≤160) :
    3≤(N.primeFactors.filter fun q => 4≤N.factorization q).card := by
  by_contra! cap
  have rank := (five_thirds_two_high_fork_restrictions ho hN h5 (Nat.le_of_lt_succ cap)).1
  omega

end OddPerfect.FiveThirds
