module

public import OddPerfect.FiveThirdsCofactor
import OddPerfect.Touchard

/-!
# An upper bound on a prime-power component of the 65/61 cofactor

BRANCH_MAP: A1.
Closure: Eliminate length-107 completions once the prime returning three
copies of its output has order 31, 61 or 107 and exceeds 10^560, under the
explicit cofactor size ceiling.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- A prime power and its divisor sum both divide 65v and are coprime.
The prime power occurs as a summand in its divisor sum, so their product is
at least the square of the component. -/
theorem cofactor_component_square_le {v p : ℕ} (hv : 0 < v)
    (balance : 61*sigma 1 v = 65*v) (hp : p ∈ v.primeFactors) :
    p^(2*v.factorization p) ≤ 65*v := by
  let e := v.factorization p
  have prime := Nat.prime_of_mem_primeFactors hp
  have power : p^e ∣ 65*v := dvd_mul_of_dvd_right (Nat.ordProj_dvd v p) 65
  have sigmaPart : sigma 1 (p^e) ∣ sigma 1 v := by
    rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hv.ne']
    exact dvd_prod_of_mem _ hp
  have sigmaDvd : sigma 1 (p^e) ∣ 65*v := balance ▸ dvd_mul_of_dvd_right sigmaPart 61
  have cop : p.Coprime (sigma 1 (p^e)) := prime.coprime_iff_not_dvd.mpr (by
    rw [Nat.dvd_iff_mod_eq_zero,sigma_prime_pow_mod_self prime]
    decide)
  have both := (cop.pow_left e).mul_dvd_of_dvd_of_dvd power sigmaDvd
  have term : p^e ≤ sigma 1 (p^e) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact Nat.le_add_left _ _
  calc
    p^(2*v.factorization p) = p^e*p^e := by rw [two_mul,pow_add]
    _ ≤ p^e*sigma 1 (p^e) := Nat.mul_le_mul_left _ term
    _ ≤ 65*v := Nat.le_of_dvd (by positivity) both

set_option exponentiation.threshold 117600 in
private theorem ceiling_comparison : 65*62^65536 ≤ (10^560 : ℕ)^(2*105) := by
  calc
    65*62^65536 = 65*((62^106)^618*62^28) := by rw [← pow_mul, ← pow_add]
    _ ≤ 10^2*((10^190)^618*10^56) := Nat.mul_le_mul (by decide)
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 62^106 ≤ 10^190) 618) (by decide))
    _ = 10^(2+(190*618+56)) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 10^(560*(2*105)) := Nat.pow_le_pow_right (by decide : 0<10)
      (by decide : 2+(190*618+56) ≤ 560*(2*105))
    _ = _ := pow_mul 10 560 (2*105)

/-- Under the stated cofactor ceiling, every prime larger than 10^560 has
exponent at most 104. -/
theorem cofactor_large_component_height_le {v p : ℕ} (hv : 0 < v)
    (balance : 61*sigma 1 v = 65*v) (hp : p ∈ v.primeFactors)
    (ceiling : v < 62^65536) (large : 10^560 < p) : v.factorization p ≤ 104 := by
  by_contra! high
  have lower := (Nat.pow_le_pow_left large.le (2*105)).trans (Nat.pow_le_pow_right
    (Nat.prime_of_mem_primeFactors hp).pos (Nat.mul_le_mul_left 2 (show 105 ≤ v.factorization p from high)))
  have upper := (cofactor_component_square_le hv balance hp).trans_lt
    (Nat.mul_lt_mul_of_pos_left ceiling (by decide : 0 < 65))
  exact (upper.trans_le ceiling_comparison).not_ge lower

/-- The forced exponent floor 154 cannot occur at a prime above 10^560
under the same explicit cofactor ceiling. -/
theorem cofactor_large_component_excluded {v p : ℕ} (hv : 0 < v)
    (balance : 61*sigma 1 v = 65*v) (hp : p ∈ v.primeFactors)
    (ceiling : v < 62^65536) (large : 10^560 < p) (height : 154 ≤ v.factorization p) : False := by
  have upper := cofactor_large_component_height_le hv balance hp ceiling large
  omega

end OddPerfect.FiveThirds
