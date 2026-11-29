module

public import OddPerfect.FiveThirdsSmallLengthFactors
public import OddPerfect.FiveThirdsLengthFiveExclusion
public import OddPerfect.FiveThirdsPrimeLengthSieve

/-!
# Prime lengths in the eleven-prime five-thirds branch

BRANCH_MAP: A1. Closure: the component at 61 cannot have composite length.
Its prime length must belong to the explicit list left by the certified
geometric-sum factors and the two four-slot interval exclusions.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction

/-- In any 65/61 cofactor, divisibility of the length at 61 by a table
index forces the corresponding prime into the cofactor. -/
theorem cofactor_sixty_one_sieve_forces_prime {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    {r : ℕ × ℕ} (row : r ∈ PrimeLengthSieve.rows) (len : r.1 ∣ v.factorization 61+1) :
    r.2 ∈ v.primeFactors := by
  obtain ⟨prime,pos,big,_,_⟩ := PrimeLengthSieve.row_checked row
  have cop := prime.coprime_iff_not_dvd.mpr (fun dvd => (Nat.le_of_dvd (by decide : 0 < 65) dvd).not_gt big)
  have len' : (r.1-1)+1 ∣ v.factorization 61+1 := by simpa only [Nat.sub_add_cancel pos] using len
  apply sixty_one_output_mem_of_length (e := r.1-1) hv h len' prime cop
  simpa only [Nat.sub_add_cancel pos] using sixty_one_prime_sieve_row_dvd_sum row

/-- Every forbidden prime output excludes all multiples of its length at
61. This conclusion allows any number of prime divisors in the witness. -/
theorem five_thirds_sixty_one_sieve_divisor_excluded {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    {r : ℕ × ℕ} (row : r ∈ PrimeLengthSieve.rows) : ¬r.1 ∣ d.factorization 61+1 := by
  obtain ⟨v,_,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  rw [same]
  exact sixty_one_prime_sieve_row_excluded hv bal hs row

/-- For an eleven-prime witness with at most two primes one modulo three,
the exponent of 61 is one less than a prime. -/
theorem five_thirds_sixty_one_prime_length {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (small : (5*d).primeFactors.card ≤ 11) :
    Nat.Prime (d.factorization 61+1) :=
  five_thirds_sixty_one_prime_length_of_five_not_dvd hd h hc small
    (five_thirds_length_five_excluded hd h hc small)

/-- The entire remaining set of lengths is contained in the published
candidate list. Membership is only a necessary condition. -/
theorem five_thirds_sixty_one_length_mem_candidates {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (small : (5*d).primeFactors.card ≤ 11) :
    d.factorization 61+1 ∈ sixtyOnePrimeLengthCandidates := by
  have prime := five_thirds_sixty_one_prime_length hd h hc small
  obtain ⟨lo,hi,res⟩ := five_thirds_sixty_one_bounded_exponent hd h hc small
  have no191 := five_thirds_length_191_excluded hd h hc small
  obtain ⟨v,_,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  rw [same] at prime lo hi res no191 ⊢
  exact sixty_one_prime_length_mem_sieve hv bal hs prime (by omega) (by omega) (by omega) no191

/-- Corresponding limits on the exponent, including both endpoints. -/
theorem five_thirds_sixty_one_prime_exponent_bounds {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (small : (5*d).primeFactors.card ≤ 11) :
    232 ≤ d.factorization 61 ∧ d.factorization 61 ≤ 21520 := by
  have := sixty_one_prime_length_candidate_bounds (five_thirds_sixty_one_length_mem_candidates hd h hc small)
  omega

end OddPerfect.FiveThirds
