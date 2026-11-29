module

public import OddPerfect.FiveThirdsLength191
public import OddPerfect.FiveThirdsLength5Grid
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import Mathlib.Tactic.NormNum.Prime

/-!
# Five cannot divide the length at 61 in the eleven-prime family

BRANCH_MAP: A1. The fourth-power sum at 61 forces 131 and 21491. Preserving
the actual exponents at these two primes excludes all four-base completions.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- The two forced cofactor primes apply to every multiple of length five. -/
theorem length_five_forces_131_and_21491 {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (len : 5 ∣ v.factorization 61+1) : 131 ∈ v.primeFactors ∧ 21491 ∈ v.primeFactors :=
  ⟨sixty_one_output_mem_of_length (e := 4) hv h len (by norm_num) (by decide) (by decide),
   sixty_one_output_mem_of_length (e := 4) hv h len (by norm_num) (by decide) (by decide)⟩

/-- The four-prime interval obstruction uses the actual exponents at both
forced primes, including their full unbounded exponent ranges. -/
theorem cofactor_length_five_excluded {v s : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (small : v.primeFactors.card ≤ 8)
    (mem : s ∈ v.primeFactors) (large : 10^32 < s) (height : 190 ≤ v.factorization 61) :
    ¬5 ∣ v.factorization 61+1 := by
  intro len
  obtain ⟨ha,hb⟩ := length_five_forces_131_and_21491 hv h len
  obtain ⟨xs,sorted,room,good,away,lower,upper⟩ := cofactor_four_fixed_components hv h hs small
    ha hb mem (by decide) (by decide) (by decide) large height
  have shape {p : ℕ} (pm : p ∈ v.primeFactors) : 4 ≤ v.factorization p ∧
      (v.factorization p%6=0 ∨ v.factorization p%6=4) :=
    ⟨FortyOneThreeLarge.four_le hv h hs pm, cofactor_exponents_mod_six hv h hs pm⟩
  exact Length5Grid.exclude (v.factorization ·) sorted good room (shape ha) (shape hb) away lower upper

/-- In a positive two-residue 5/3 witness with at most eleven primes in 5d,
five cannot divide the component length at 61. -/
theorem five_thirds_length_five_excluded {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) : ¬5 ∣ d.factorization 61+1 := by
  obtain ⟨v,decomp,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  obtain ⟨p,pv,large⟩ := five_thirds_large_cofactor_prime hd h hc small hv decomp
  have card := cofactor_support_card_add_three hv bal decomp
  have lower := (five_thirds_sixty_one_exponent_range_of_card_le_eleven hd h hc small).1
  rw [same] at lower ⊢
  exact cofactor_length_five_excluded hv bal hs (by omega) pv large lower

end OddPerfect.FiveThirds
