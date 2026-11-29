module

public import OddPerfect.FiveThirdsResidual233
public import OddPerfect.FiveThirdsResidualFloorCheck
public import OddPerfect.FiveThirdsResidualSlotsRows
import Mathlib.Tactic.NormNum.Prime

/-!
# A prime outside the supplier after removing two named factors

BRANCH_MAP: A1. A nontrivial fifth power of the residual modulo 61³
forces an actual prime distinct from the eighteenth-lift supplier.
With both named primes below its certified floor, the support interval
test has at most three free bases.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- A fifth-power failure in any positive divisor of the prime-length
geometric sum forces a cofactor prime with the same failure. -/
theorem cofactor_stripped_prime {v n R : ℕ} (hv : 0 < v) (bal : 61*sigma 1 v = 65*v)
    (primeLen : n.Prime) (lo : 13 < n) (len : n ∣ v.factorization 61+1)
    (pos : 0 < R) (div : R ∣ sixtyOneGeometricSum n) (bad : ¬R^5 ≡ 1 [MOD 61^3]) :
    ∃ q ∈ v.primeFactors, q ∣ R ∧ (¬61^3 ∣ q^5-1) ∧
      ∀ s : ℕ, 61^18 ∣ s^5-1 → q ≠ s := by
  obtain ⟨q,mem,power⟩ := residual_prime_power_not_one pos bad
  have prime := Nat.prime_of_mem_primeFactors mem
  have qr := Nat.dvd_of_mem_primeFactors mem
  have geom := qr.trans div
  have cop := (sixty_one_prime_length_coprime_65 primeLen lo).coprime_dvd_left geom
  have restore : n-1+1=n := by omega
  have qv := sixty_one_output_mem_of_length (e:=n-1) hv bal (restore.symm ▸ len)
    prime cop (restore.symm ▸ geom)
  have low : ¬61^3 ∣ q^5-1 := by
    intro dvd
    have unit := ((Nat.modEq_iff_dvd' (Nat.one_le_pow 5 q prime.pos)).mpr dvd).symm
    apply power
    simpa only [← pow_mul,Nat.mul_comm 5,one_pow] using unit.pow (R.factorization q)
  exact ⟨q,qv,qr,low,fun _ high eq => low (eq ▸ (show 61^3 ∣ 61^18 by decide +kernel).trans high)⟩

namespace ResidualSlots
open ResidualFloor

private theorem row_prime_length {r : Row} (h : r ∈ regularRows) : r.length.Prime := by
  simp only [regularRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option exponentiation.threshold 22000 in
private theorem row_arithmetic {r : Row} (h : r ∈ regularRows) :
    13 < r.length ∧ 0 < residual r.length r.a r.b ∧
    (r.a*r.b*residual r.length r.a r.b)*60 = 61^r.length-1 ∧
    ¬(residual r.length r.a r.b)^5 ≡ 1 [MOD 61^3] := by
  have checked : regularRows.all (fun row =>
    let R := residual row.length row.a row.b
    decide (13 < row.length ∧ 0 < R ∧
      (row.a*row.b*R)*60 = 61^row.length-1 ∧ R^5 % (61^3) ≠ 1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r h)

/-- All 22 rows force an extra prime, even without a support bound. -/
theorem stripped_output {v : ℕ} {r : Row} (hv : 0 < v) (bal : 61*sigma 1 v = 65*v)
    (row : r ∈ regularRows) (len : r.length ∣ v.factorization 61+1) :
    ∃ q ∈ v.primeFactors, q ∣ residual r.length r.a r.b ∧
      (¬61^3 ∣ q^5-1) ∧ ∀ s : ℕ, 61^18 ∣ s^5-1 → q ≠ s := by
  obtain ⟨lo,pos,fac,bad⟩ := row_arithmetic row
  have eq : sixtyOneGeometricSum r.length * 60 = 61^r.length-1 :=
    geom_sum_mul_of_one_le (by decide : 1 ≤ 61) _
  have same := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 60) (eq.trans fac.symm)
  apply cofactor_stripped_prime hv bal (row_prime_length row) lo len pos _ bad
  rw [same]
  exact dvd_mul_left _ _

end ResidualSlots
end OddPerfect.FiveThirds
