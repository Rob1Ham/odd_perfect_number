module

public import OddPerfect.FiveThirds257Count
public import OddPerfect.FiveThirdsLengths
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality

/-!
# Forbidden exponents and six required primes at 65537

BRANCH_MAP: A1.
Closure: rule out every exact-four candidate containing 65537 and at most fourteen distinct prime divisors.
For each admissible exponent below 30, a prime outside the permitted residue
support divides the component sum. At lengths seven and eleven the entire
geometric sum is prime, as certified by the Lucas witnesses below.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem length_seven_prime : Nat.Prime 79236625382393117320177582087 := by
  primality (cert := .witnesses [
    .lucas {root := 3, primeFactors := [2, 3, 7, 11, 13, 37, 97, 241, 331, 673, 65537, 116085511]},
    .lucas {root := 3, primeFactors := [2]},
    .lucas {root := 3, primeFactors := [2, 3, 5, 1289839]},
    .lucas {root := 3, primeFactors := [2, 3, 11, 19543]},
    .lucas {root := 3, primeFactors := [2, 3, 3257]},
    .lucas {root := 3, primeFactors := [2, 11, 37]}])

private theorem length_eleven_prime : Nat.Prime 1461746964244473690837367624619975106327089709067 := by
  primality (cert := .witnesses [
    .lucas {root := 5, primeFactors := [2, 3, 11, 331, 3571, 65537, 37693451, 137055701, 18447588515819683841]},
    .lucas {root := 2, primeFactors := [2, 3, 5, 7, 17]},
    .lucas {root := 3, primeFactors := [2]},
    .lucas {root := 2, primeFactors := [2, 5, 337, 2237]},
    .lucas {root := 2, primeFactors := [2, 13, 43]},
    .lucas {root := 2, primeFactors := [2, 5, 17, 80621]},
    .lucas {root := 2, primeFactors := [2, 5, 29, 139]},
    .lucas {root := 3, primeFactors := [2, 5, 8681, 49477, 65537]},
    .lucas {root := 15, primeFactors := [2, 5, 7, 31]},
    .lucas {root := 11, primeFactors := [2, 3, 7, 19, 31]}])

/-- If 65537 occurs, none of the nine admissible positive exponents below 30
can occur, regardless of the total number of primes. -/
theorem residual_65537_exponent_ge_thirty {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) (hd : 65537 ∣ u) :
    30 ≤ u.factorization 65537 := by
  have prime : Nat.Prime 65537 := by norm_num
  have hp := Nat.mem_primeFactors.mpr ⟨prime,hd,hu⟩
  have even := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq 65537 prime)
  have positive := prime.factorization_pos_of_dvd hu hd
  have length := three_not_dvd_residual_length hu h hs hp
  have reject {e q : ℕ} (he : u.factorization 65537 = e) (hq : q.Prime)
      (hclass : q%3=1) (away : ¬q ∣ 13*61^3)
      (hout : q ∣ ∑ i ∈ range (e+1), 65537^i) : False := by
    have no := residual_forbids_component_divisor hu h hs hp hq hclass away
    rw [he,sigma_one_apply_prime_pow prime] at no
    exact no hout
  by_contra! small
  have options : u.factorization 65537=4 ∨ u.factorization 65537=6 ∨
      u.factorization 65537=10 ∨ u.factorization 65537=12 ∨ u.factorization 65537=16 ∨
      u.factorization 65537=18 ∨ u.factorization 65537=22 ∨ u.factorization 65537=24 ∨
      u.factorization 65537=28 := by omega
  rcases options with e|e|e|e|e|e|e|e|e
  · exact reject e (by norm_num : Nat.Prime 3571) (by decide) (by decide) (by decide)
  · exact reject e length_seven_prime (by decide) (by decide) (by decide)
  · exact reject e length_eleven_prime (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 79) (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 919) (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 229) (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 691) (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 3571) (by decide) (by decide) (by decide)
  · exact reject e (by norm_num : Nat.Prime 349) (by decide) (by decide) (by decide)

/-- The Fermat-prime count at 65537, using its certified exponent floor. -/
theorem residual_65537_six {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hd : 65537 ∣ u) :
    6 ≤ (u.primeFactors.filter (fun p => p%65537=1)).card := by
  have lower := residual_65537_exponent_ge_thirty hu hsq h hs hd
  exact residual_fermat_six (k:=16) hu hsq h hs (by norm_num) (by decide) (by decide) (by omega)

end OddPerfect.FiveThirds
