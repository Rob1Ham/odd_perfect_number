module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.PrimeFin

/-!
# Isolating a fixed integer within a bounded prime-support stratum

BRANCH_MAP: ROOT. Determine how the moving-modulus construction behaves
when comparison cores have at most as many prime divisors as the fixed core.
Reduction modulo C² then isolates C among all positive such integers.
-/

public section
namespace OddPerfect

/-- Reducing modulo C² isolates a positive core among positive integers with
at most the same number of distinct prime divisors. -/
theorem core_eq_of_modEq_sq_of_primeFactors_card_le {C D : ℕ} (hc : 1<C) (hd : 0<D)
    (hmod : D≡C [MOD C^2]) (hcard : D.primeFactors.card≤C.primeFactors.card) : D=C := by
  have cc : C∣C^2 := dvd_pow_self C (by decide)
  obtain ⟨k,rfl⟩ := (hmod.dvd_iff cc).mpr dvd_rfl
  have c0 : C≠0 := by omega
  have k0 : k≠0 := fun ek => by simp [ek] at hd
  have km : k≡1 [MOD C] := Nat.ModEq.mul_left_cancel' c0 (by simpa [pow_two] using hmod)
  have cop : k.Coprime C := by simpa [Nat.coprime_iff_gcd_eq_one] using km.gcd_eq
  rw [Nat.primeFactors_mul c0 k0, Finset.card_union_of_disjoint cop.symm.disjoint_primeFactors] at hcard
  obtain ek | ek := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp (by omega : k.primeFactors.card=0))
  · exact False.elim (k0 ek)
  · simp [ek]

end OddPerfect
