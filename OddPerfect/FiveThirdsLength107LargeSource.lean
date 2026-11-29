module

public import OddPerfect.FiveThirdsLength107ReturnRoots
public import OddPerfect.FiveThirdsComponentSize
import all OddPerfect.FiveThirdsComponentSize
import Mathlib.FieldTheory.Finite.Basic
import OddPerfect.Order
import OddPerfect.Touchard

/-!
# Excluding the large cubic supplier at length 107

BRANCH_MAP: A1.
Closure: Under the explicit cofactor ceiling, a component above 10^32 with
length divisible by five cannot return the cube of the length-107 output.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction

private abbrev Q := length107Output

set_option exponentiation.threshold 128000 in
/-- At these bases the component-square bound already puts the length below Q. -/
private theorem large_base_length_le {v p : ℕ} (hv : 0 < v) (balance : 61*sigma 1 v = 65*v)
    (hp : p ∈ v.primeFactors) (ceiling : v < 62^65536) (large : 10^32 < p) :
    v.factorization p+1 ≤ 2000 := by
  by_contra! high
  have height : 2000 ≤ v.factorization p := by omega
  have lower : (10^560:ℕ)^(2*105) ≤ p^(2*v.factorization p) := calc
    _ = 10^(560*(2*105)) := (pow_mul _ _ _).symm
    _ ≤ 10^(32*(2*2000)) := Nat.pow_le_pow_right (by decide : 0<10) (by decide)
    _ = (10^32)^(2*2000) := pow_mul _ _ _
    _ ≤ p^(2*2000) := Nat.pow_le_pow_left large.le _
    _ ≤ _ := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (Nat.mul_le_mul_left 2 height)
  have upper := (cofactor_component_square_le hv balance hp).trans_lt
    (Nat.mul_lt_mul_of_pos_left ceiling (by decide : 0 < 65))
  exact (upper.trans_le ceiling_comparison).not_ge lower

set_option maxRecDepth 4000 in
private theorem bounded_orders : ∀ i : Fin 401,
    1 < i.val → ¬2 ∣ i.val → ¬3 ∣ i.val → i.val ∣ Q-1 →
    i.val=31 ∨ i.val=61 ∨ i.val=107 := by decide +kernel

/-- Work directly modulo the cube. Euler's theorem puts its order in
Q²(Q−1), and the component length is too short for a factor of Q in the order. -/
theorem length107_large_cubic_source_excluded {v p : ℕ} (hv : 0<v)
    (balance : 61*sigma 1 v = 65*v) (hp : p ∈ v.primeFactors)
    (ceiling : v < 62^65536) (large : 10^32 < p)
    (mod : v.factorization p%6=0 ∨ v.factorization p%6=4) (five : 5 ∣ v.factorization p+1)
    (cube : length107Output^3 ∣ sigma 1 (p^v.factorization p)) : False := by
  let e := v.factorization p
  let m := orderOf (p : ZMod (Q^3))
  have prime := Nat.prime_of_mem_primeFactors hp
  have primeQ : Q.Prime := length_one_hundred_seven_output_prime
  let : Fact Q.Prime := ⟨primeQ⟩
  have cap : e+1 ≤ 2000 := large_base_length_le hv balance hp ceiling large
  have short : e+1 < Q := cap.trans_lt (by decide : 2000 < Q)
  have qcube : Q ∣ Q^3 := dvd_pow_self Q (by decide : 3 ≠ 0)
  have divides : Q ∣ sigma 1 (p^e) := qcube.trans cube
  have distinct : p ≠ Q := by
    intro eq
    rw [eq,Nat.dvd_iff_mod_eq_zero,sigma_prime_pow_mod_self primeQ] at divides
    exact Nat.noConfusion divides
  have nonidentity : (p : ZMod Q) ≠ 1 := by
    intro one
    rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff prime primeQ,ite_eq_left one] at divides
    exact short.not_ge (Nat.le_of_dvd (Nat.succ_pos _) divides)
  have geom : sigma 1 (p^e) * (p-1) = p^(e+1)-1 := by
    rw [sigma_one_apply_prime_pow prime,geom_sum_mul_of_one_le prime.one_lt.le]
  have full : Q^3 ∣ p^(e+1)-1 := geom ▸ dvd_mul_of_dvd_left cube (p-1)
  have toZMod {n : ℕ} (cong : p^n ≡ 1 [MOD Q^3]) : (p : ZMod (Q^3))^n = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr cong
  have len : m ∣ e+1 := orderOf_dvd_iff_pow_eq_one.mpr (toZMod
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ prime.pos)).mpr full).symm)
  have pos := Nat.pos_of_dvd_of_pos len (Nat.succ_pos _)
  have ltQ := (Nat.le_of_dvd (Nat.succ_pos _) len).trans_lt short
  have factor : m ∣ Q^2*(Q-1) := by
    rw [← Nat.totient_prime_pow_succ primeQ 2]
    exact orderOf_dvd_iff_pow_eq_one.mpr (toZMod (Nat.ModEq.pow_totient
      (((Nat.coprime_primes prime primeQ).mpr distinct).pow_right 3)))
  have cop := primeQ.coprime_iff_not_dvd.mpr (fun h => ltQ.not_ge (Nat.le_of_dvd pos h))
  have group : m ∣ Q-1 := (cop.symm.pow_right 2).dvd_of_dvd_mul_left factor
  have neq : m ≠ 1 := by
    intro eq
    have one : (p : ZMod (Q^3)) = 1 := orderOf_eq_one_iff.mp eq
    have cong := (ZMod.natCast_eq_natCast_iff p 1 (Q^3)).mp (by simpa using one)
    exact nonidentity (by simpa using (ZMod.natCast_eq_natCast_iff p 1 Q).mpr (cong.of_dvd qcube))
  have fiveCop : Nat.Coprime 5 m := (by decide +kernel : Nat.Coprime 5 (Q-1)).coprime_dvd_right group
  have together : 5*m ∣ e+1 := fiveCop.mul_dvd_of_dvd_of_dvd five len
  have size := Nat.le_of_dvd (Nat.succ_pos _) together
  have odd : ¬2 ∣ e+1 := by dsimp only [e]; omega
  have three : ¬3 ∣ e+1 := by dsimp only [e]; omega
  have fit (a b : ℕ) (hab : 5*a ≤ b+1) (hb : b+1 ≤ 2000) : a < 401 := by omega
  have mgt : 1 < m := lt_of_le_of_ne pos neq.symm
  have choices := bounded_orders ⟨m,fit m e size cap⟩ mgt
    (fun hd => odd (hd.trans len)) (fun hd => three (hd.trans len)) group
  change m=31 ∨ m=61 ∨ m=107 at choices
  have period : (p : ZMod (Q^3))^m = 1 := pow_orderOf_eq_one (p : ZMod (Q^3))
  have cong : p^m ≡ 1 [MOD Q^3] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow,Nat.cast_one] using period)
  have root := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ prime.pos)).mp cong.symm
  have huge := length107_cubic_return_root_large prime.one_lt choices root
  have floor (a b : ℕ) (orders : a=31 ∨ a=61 ∨ a=107) (hab : 5*a ≤ b+1) : 154 ≤ b := by omega
  exact cofactor_large_component_excluded hv balance hp ceiling huge (floor m e choices size)

end OddPerfect.FiveThirds
