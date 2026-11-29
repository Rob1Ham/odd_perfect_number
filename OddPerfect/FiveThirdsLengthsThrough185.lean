module

public import OddPerfect.FiveThirdsLengthsThrough101
public import OddPerfect.FiveThirdsLength107Exclusion
public import OddPerfect.FiveThirdsLength131Prime
public import OddPerfect.FiveThirdsPrefixSize
import OddPerfect.FiveThirdsComponentSize
import OddPerfect.FiveThirdsSevenSuppliers
import all OddPerfect.FiveThirdsSixtyOneLengths
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality

/-!
# Exponent lengths at 61 through 185

BRANCH_MAP: A1. A prime congruent to one modulo three in a geometric sum at
61 excludes every multiple of that length in the two-residue branch.
Combining the exclusions with the eight-prime cofactor height bounds both
ends of the exponent range once length 107 is excluded.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction

/-- The input to the independently verified length-131 primality certificate. -/
abbrev largeLength131Factor : ℕ :=
  7063710033610313565223040838729247361021023767797198895027533720324306441941097429888907899498964593866705306977802495109064349690653621423520789474656380152855885912993

private theorem length179_output_prime : Nat.Prime 1645822532962212503188428871 := by
  primality (cert := .witnesses [
    .lucas {root := 3, primeFactors := [2,3,5,31,53,179,331,1609,350257236614783]},
    .lucas {root := 5, primeFactors := [2,7,19,1949,675606223]},
    .lucas {root := 6, primeFactors := [2,3,83,452213]},
    .lucas {root := 2, primeFactors := [2,131,863]}])
    [(by norm_num : Nat.Prime 1609), (by norm_num : Nat.Prime 1949)]

/-- Each pair gives a length and a prime divisor of the geometric sum at 61. -/
@[expose] def sixtyOneRowsThrough185 : List (ℕ × ℕ) :=
  [(25,342989401), (31,1489), (113,6209803), (131,largeLength131Factor),
   (137,312446311), (149,13411), (167,201403), (173,2039671),
   (179,1645822532962212503188428871), (185,4441)]

private theorem rows_prime (r : ℕ × ℕ) (hr : r ∈ sixtyOneRowsThrough185) : Nat.Prime r.2 := by
  simp only [sixtyOneRowsThrough185, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Nat.Prime 342989401
    primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,13,43973]}])
      [(by norm_num : Nat.Prime 43973)]
  · norm_num
  · change Nat.Prime 6209803
    primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,43,71,113]}])
  · exact length_one_hundred_thirty_one_output_prime
  · change Nat.Prime 312446311
    primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2,3,5,11,137,6911]},
      .lucas {root := 7, primeFactors := [2,5,691]}])
  · norm_num
  · change Nat.Prime 201403
    primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,67,167]}])
  · change Nat.Prime 2039671
    primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,131,173]}])
  · exact length179_output_prime
  · norm_num

set_option maxRecDepth 4000 in
private theorem rows_arithmetic : ∀ r ∈ sixtyOneRowsThrough185,
    0 < r.1 ∧ r.2 % 3 = 1 ∧ r.2 ≠ 61 ∧ ¬r.2 ∣ 65 ∧
    r.2 ∣ ∑ i ∈ Finset.range r.1, (61:ℕ)^i := by decide +kernel

/-- Exclude all multiples of each certified length, including at exponents
beyond the range used below. -/
theorem sixty_one_excluded_length_through_185 {v s q : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v = 65*v) (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61)
    (row : (s,q) ∈ sixtyOneRowsThrough185) : ¬s ∣ v.factorization 61+1 := by
  obtain ⟨pos, res, distinct, cop, out⟩ := rows_arithmetic _ row
  apply length_excludes_output hv h hs pos (rows_prime _ row) res distinct cop
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61), Nat.sub_add_cancel pos]
  exact out

private theorem covered_lengths : ∀ i : Fin 190, 106 ≤ i.val → i.val%6 = 4 →
    107 ∣ i.val+1 ∨ 11 ∣ i.val+1 ∨ 17 ∣ i.val+1 ∨ 23 ∣ i.val+1 ∨
    sixtyOneRowsThrough185.any (fun r => (i.val+1)%r.1 == 0) = true := by decide +kernel

theorem sixty_one_exponent_ge_190_of_ge_106 {v : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v = 65*v) (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61)
    (lower : 106 ≤ v.factorization 61) (no107 : ¬107 ∣ v.factorization 61+1) :
    190 ≤ v.factorization 61 := by
  by_contra! small
  have rem := sixty_one_exponent_mod_six hv h hs
  rcases covered_lengths ⟨_,small⟩ lower rem with hit | hit | hit | hit | hit
  · exact no107 hit
  · exact (sixty_one_length_exclusions hv h hs).1 hit
  · exact (sixty_one_length_exclusions hv h hs).2 hit
  · exact sixty_one_further_length_exclusions (s := 23) hv h hs (by decide) hit
  · obtain ⟨⟨s,q⟩, row, zero⟩ := List.any_eq_true.mp hit
    exact sixty_one_excluded_length_through_185 hv h hs row (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp zero))

private theorem rounded_upper {e : ℕ} (upper : e < 32899) (res : e%6 = 4) : e ≤ 32896 := by omega

private theorem height_comparison : 65*62^65536 < (61:ℕ)^(2*32899) := by decide +kernel

set_option exponentiation.threshold 66000 in
/-- At most eleven support primes leave the exponent at 61 in this range
once the independent length-107 exclusion is applied. -/
theorem five_thirds_sixty_one_range_through_185 {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) (no107 : ¬107 ∣ d.factorization 61+1) :
    190 ≤ d.factorization 61 ∧ d.factorization 61 ≤ 32896 ∧ d.factorization 61%6 = 4 := by
  obtain ⟨v, decomp, hv, balance, residues, same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have prior := five_thirds_sixty_one_ge_one_hundred_six_of_card_le_eleven hd h hc small
  rw [same] at prior no107 ⊢
  have rem := sixty_one_exponent_mod_six hv balance residues
  refine ⟨sixty_one_exponent_ge_190_of_ge_106 hv balance residues prior no107, ?_, rem⟩
  have card := cofactor_support_card_add_three hv balance decomp
  have ceiling := cofactor_lt_height_of_card_le_eight hv balance (by omega)
  have mem : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv balance).2.2.2, hv.ne'⟩
  have bound := (cofactor_component_square_le hv balance mem).trans_lt
    ((Nat.mul_lt_mul_of_pos_left ceiling (by decide : 0 < 65)).trans height_comparison)
  have below : v.factorization 61 < 32899 := by
    by_contra! large
    exact bound.not_ge (Nat.pow_le_pow_right (by decide : 0 < 61) (Nat.mul_le_mul_left 2 large))
  exact rounded_upper below rem

/-- Every positive two-residue witness with at most eleven primes in 5d
has exponent at 61 between 190 and 32896, congruent to four modulo six. -/
theorem five_thirds_sixty_one_exponent_range_of_card_le_eleven {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) :
    190 ≤ d.factorization 61 ∧ d.factorization 61 ≤ 32896 ∧ d.factorization 61%6 = 4 :=
  five_thirds_sixty_one_range_through_185 hd h hc small (five_thirds_length_107_excluded hd h hc small)

end OddPerfect.FiveThirds
