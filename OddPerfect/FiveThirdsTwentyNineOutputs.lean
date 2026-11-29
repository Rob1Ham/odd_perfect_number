module

public import OddPerfect.FiveThirdsTwentyNineExponent
import OddPerfect.Order
import Mathlib.FieldTheory.Finite.Basic

/-!
# Prime divisors of the component sum at 29

BRANCH_MAP: A1.
Closure: Exclude every candidate in the two-residue-prime branch having
a prime divisor below 227 in the divisor sum of its exact power of 29.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction

private theorem small_orders : ∀ q : Fin 227, q.val.Prime →
    ∀ r ∈ (q.val-1).divisors, r ∣ 19 ∨ ∃ s ∈ r.primeFactors, s ≠ 19 ∧ s < 97 := by
  decide +kernel

private theorem small_nineteenth_roots : ∀ q : Fin 227, q.val.Prime →
    ((29 : ℕ) : ZMod q.val)^19 = 1 → q.val = 2 ∨ q.val = 7 := by
  decide +kernel

/-- Every prime divisor of the component sum at 29 is at least 227. -/
theorem twenty_nine_component_output_ge_227 {d q : ℕ} (hd : 0 < d)
    (h : 3 * sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (h29 : 29 ∣ d) (hq : q.Prime) (hout : q ∣ sigma 1 (29 ^ d.factorization 29)) :
    227 ≤ q := by
  by_contra! small
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff (by decide : Nat.Prime 29) hq] at hout
  have noRoot : ((29 : ℕ) : ZMod q)^19 ≠ 1 := by
    intro root
    obtain rfl | rfl := small_nineteenth_roots ⟨q,small⟩ hq root
    · rw [if_pos (by decide : ((29 : ℕ) : ZMod 2) = 1)] at hout
      have := twenty_nine_length_prime_divisor hd h hc h29 hq hout
      omega
    · rw [if_pos (by decide : ((29 : ℕ) : ZMod 7) = 1)] at hout
      have := twenty_nine_length_prime_divisor hd h hc h29 hq hout
      omega
  have neOne : ((29 : ℕ) : ZMod q) ≠ 1 := fun he => noRoot (by rw [he,one_pow])
  rw [if_neg neOne] at hout
  letI : Fact q.Prime := ⟨hq⟩
  have neZero : ((29 : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,orderOf_zero,zero_dvd_iff] at hout
    omega
  have dvdCard := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one neZero)
  obtain divides | ⟨s,hs,other,lt⟩ := small_orders ⟨q,small⟩ hq _
    (Nat.mem_divisors.mpr ⟨dvdCard,(Nat.sub_pos_of_lt hq.one_lt).ne'⟩)
  · exact noRoot (orderOf_dvd_iff_pow_eq_one.mp divides)
  · have allowed := twenty_nine_length_prime_divisor hd h hc h29 (Nat.prime_of_mem_primeFactors hs)
      ((Nat.dvd_of_mem_primeFactors hs).trans hout)
    exact allowed.elim other (Nat.not_le_of_lt lt)

/-- At length 113, the prime 227 actually divides the geometric sum. -/
theorem two_twenty_seven_dvd_twenty_nine_length_113 : 227 ∣ sigma 1 (29^112) := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 29)]
  decide +kernel

end OddPerfect.FiveThirds
