module

public import OddPerfect.FiveThirdsResidualFloorCheck
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement

/-!
# Turning the arithmetic progression certificate into a residual prime floor

BRANCH_MAP: A1. For an odd prime length n, a prime divisor of a residual
coprime to 60 gives 61 exact order n. It is one modulo 2n and therefore
falls within the integer certificate whenever it is at most the cutoff.
-/

public section
namespace OddPerfect.FiveThirds.ResidualFloor

theorem residual_prime_in_progression {n q R : Nat} (primeLength : n.Prime) (oddLength : Odd n)
    (div : R ∣ 61^n-1) (cop : R.Coprime 60) (prime : q.Prime) (factor : q ∣ R) :
    2*n ∣ q-1 := by
  let _ : NeZero q := ⟨prime.ne_zero⟩
  have powerDvd := factor.trans div
  have con := (Nat.modEq_iff_dvd' (Nat.one_le_pow n 61 (by decide))).mpr powerDvd
  have power : (61 : ZMod q)^n = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (61^n) 1 q).mpr con.symm
  have unit : IsUnit (61 : ZMod q) := by
    apply isUnit_of_mul_isUnit_right (x := (61 : ZMod q)^(n-1))
    rw [← pow_succ, Nat.sub_add_cancel primeLength.pos, power]
    exact isUnit_one
  have ord := orderOf_dvd_of_pow_eq_one power
  have notSixty : ¬q ∣ 60 := prime.coprime_iff_not_dvd.mp (cop.coprime_dvd_left factor)
  have notOne : orderOf (61 : ZMod q) ≠ 1 := by
    intro one
    have eq := orderOf_eq_one_iff.mp one
    have mod : 61 ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff 61 1 q).mp (by simpa using eq)
    exact notSixty ((Nat.modEq_iff_dvd' (by decide : 1 ≤ 61)).mp mod.symm)
  have eqn := ((Nat.dvd_prime primeLength).mp ord).resolve_left notOne
  obtain ⟨u,hu⟩ := unit
  have cyc : u^(q-1) = 1 := by
    rw [← Nat.totient_prime prime, ← ZMod.card_units_eq_totient]
    exact pow_card_eq_one
  have rp : (61 : ZMod q)^(q-1)=1 := by
    rw [←hu]
    exact congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) cyc
  have steps := orderOf_dvd_of_pow_eq_one rp
  rw [eqn] at steps
  have odd : q%2=1 := by
    have ne : q ≠ 2 := fun eq => notSixty (eq ▸ (by decide : 2 ∣ 60))
    obtain ⟨k,hk⟩ := prime.odd_of_ne_two ne
    omega
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr oddLength.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (by omega) steps

theorem residual_floor {n a b bound depth q : Nat} (checked : floorCheck n a b bound depth = true)
    (primeLength : n.Prime) (oddLength : Odd n) (div : residual n a b ∣ 61^n-1)
    (cop : (residual n a b).Coprime 60) (prime : q.Prime) (factor : q ∣ residual n a b) :
    bound < q := by
  by_contra! small
  obtain ⟨k,hk⟩ := residual_prime_in_progression primeLength oddLength div cop prime factor
  have qpos := prime.one_lt
  have kpos : 0 < k := by
    by_contra! z
    have eq : k=0 := by omega
    rw [eq,Nat.mul_zero] at hk
    omega
  have cut : 2*n*k ≤ bound-1 := by omega
  have count : k ≤ (bound-1)/(2*n) := (Nat.le_div_iff_mul_le (by have := primeLength.pos; omega)).mpr
    (by simpa only [Nat.mul_comm k] using cut)
  have eq : 2*n+1+(2*n)*(k-1)=q := by
    have add : k = 1+(k-1) := by omega
    have parts := congrArg (fun j => 2*n*j) add
    simp only [Nat.mul_add,Nat.mul_one] at parts
    omega
  exact floorCheck_avoids checked (show k-1 < (bound-1)/(2*n) by omega) (eq ▸ prime.one_lt) (eq ▸ factor)


end OddPerfect.FiveThirds.ResidualFloor
