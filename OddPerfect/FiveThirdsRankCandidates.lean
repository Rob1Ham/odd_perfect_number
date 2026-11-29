module

public import OddPerfect.FiveThirdsRankHeight
public import OddPerfect.FiveThirdsThreePrimeOutputs
public import OddPerfect.FiveThirdsPrimeOutputCount

/-!
# Remaining lengths at 61 after the support and height tests

BRANCH_MAP: A1. A witness in the eleven-prime, two-residue branch must satisfy
both the height bound from its ordered primes and all fifteen three-output
exclusions. The resulting list has 417 distinct prime lengths.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction

/-- Necessary prime lengths after the height and three-output exclusions. -/
@[expose] def rankPrimeLengthCandidates : List ℕ :=
  sixtyOnePrimeLengthCandidates.filter (fun n => decide (n ≤ 11057) && !threeOutputLengths.contains n)

/-- Every witness in this branch has an exponent length in the shorter list. -/
theorem five_thirds_sixty_one_length_mem_rank_candidates {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) :
    d.factorization 61+1 ∈ rankPrimeLengthCandidates := by
  have upper := five_thirds_sixty_one_exponent_le_11056 hd h hc small
  have excluded : d.factorization 61+1 ∉ threeOutputLengths :=
    fun mem => five_thirds_three_output_length_excluded hd h hc small mem (dvd_refl _)
  apply List.mem_filter.mpr
  exact ⟨five_thirds_sixty_one_length_mem_candidates hd h hc small,
    by simp [show d.factorization 61+1 ≤ 11057 by omega, excluded]⟩

/-- No candidate occurs twice, and every entry is a prime. -/
theorem rank_prime_lengths_distinct_prime :
    rankPrimeLengthCandidates.Nodup ∧ ∀ n ∈ rankPrimeLengthCandidates, Nat.Prime n :=
  ⟨sixty_one_prime_length_candidates_nodup.filter _, fun _ mem =>
    sixty_one_prime_length_candidate_prime (List.mem_filter.mp mem).1⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
/-- Exact size and inclusive endpoints of the remaining list. -/
theorem rank_prime_lengths_count_bounds :
    rankPrimeLengthCandidates.length = 417 ∧ 233 ∈ rankPrimeLengthCandidates ∧
    11003 ∈ rankPrimeLengthCandidates ∧ rankPrimeLengthCandidates.all (· ≤ 11003) = true := by
  decide +kernel

/-- Exponents outside the inclusive range 232 to 11002 are impossible in this branch. -/
theorem five_thirds_sixty_one_rank_exponent_bounds {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) :
    232 ≤ d.factorization 61 ∧ d.factorization 61 ≤ 11002 := by
  have mem := five_thirds_sixty_one_length_mem_rank_candidates hd h hc small
  have lo := (sixty_one_prime_length_candidate_bounds (List.mem_filter.mp mem).1).1
  have hi := of_decide_eq_true (List.all_eq_true.mp rank_prime_lengths_count_bounds.2.2.2 _ mem)
  omega

end OddPerfect.FiveThirds
