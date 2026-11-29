module

public import OddPerfect.FiveThirdsLowRootTransfer
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Size of the only possible low-lift divisor of a geometric sum

BRANCH_MAP: A1. If the other divisors of the length-n sum lift to the
eighteenth power, the full multiplicity of the remaining prime transfers
the fifth-power congruence to that prime. It then consumes a position
above 10^17, which excludes a third such base in the cofactor.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

set_option exponentiation.threshold 12000

/-- If every other prime divisor is an eighteenth-lift fifth root, a divisor
above a billion of the geometric sum must exceed 10^17 throughout the
certified length range. The multiplicities of all divisors are unrestricted. -/
theorem geometric_sole_low_output_large {n q : ℕ} (lo : 18 ≤ n) (hi : n ≤ 11057)
    (large : 10^9 < q)
    (mem : q ∈ ((61^n-1)/60).primeFactors)
    (others : ∀ r ∈ ((61^n-1)/60).primeFactors, r ≠ q → 61^18 ∣ r^5-1) :
    10^17 < q := by
  let G : ℕ := (61^n-1)/60
  change q ∈ G.primeFactors at mem
  have nonzero := (Nat.mem_primeFactors.mp mem).2.2
  let b := G.factorization q
  have prime := Nat.prime_of_mem_primeFactors mem
  have pos : 0 < b := prime.factorization_pos_of_dvd nonzero (Nat.dvd_of_mem_primeFactors mem)
  have cap : b ≤ 2193 := by
    by_contra! over
    have left : (10^9)^2194 ≤ q^b :=
      (Nat.pow_le_pow_left large.le 2194).trans (Nat.pow_le_pow_right prime.pos (by omega))
    have factor : q^b ≤ G := Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) (Nat.ordProj_dvd G q)
    have upper : G ≤ 61^11057 :=
      ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans
        (Nat.pow_le_pow_right (by decide : 0 < 61) hi)
    exact (by decide +kernel : 61^11057 < (10^9)^2194).not_ge (left.trans (factor.trans upper))
  let F := G.primeFactors.erase q
  have unit : ∀ r ∈ F, (r^(G.factorization r))^5 ≡ 1 [MOD 61^18] := by
    intro r hr
    obtain ⟨different,member⟩ := mem_erase.mp hr
    have pr := Nat.prime_of_mem_primeFactors member
    have single := ((Nat.modEq_iff_dvd' (Nat.one_le_pow 5 r pr.pos)).mpr
      (others r member different)).symm
    simpa only [←pow_mul,Nat.mul_comm 5,one_pow] using single.pow (G.factorization r)
  have product := Nat.ModEq.prod_one unit
  rw [Finset.prod_pow] at product
  have fact : (∏ r ∈ F, r^(G.factorization r)) * q^b = G :=
    (G.primeFactors.prod_erase_mul (fun r => r^(G.factorization r)) mem).trans
      (Nat.prod_factorization_pow_eq_self nonzero)
  have transfer : q^(5*b) ≡ G^5 [MOD 61^18] := by
    conv_rhs => rw [← fact, mul_pow]
    have exponents : q^(5*b) = (q^b)^5 := by rw [Nat.mul_comm 5 b,pow_mul]
    rw [exponents]
    simpa only [one_mul] using (product.mul_right ((q^b)^5)).symm
  by_contra! small
  exact LowRootTransfer.geometric_sum_low_root_transfer lo pos cap small transfer

end OddPerfect.FiveThirds
