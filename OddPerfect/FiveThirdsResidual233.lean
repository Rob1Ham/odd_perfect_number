module

public import OddPerfect.FiveThirdsLength191
import all OddPerfect.Primitive
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# A compulsory prime distinct from the lifted supplier

BRANCH_MAP: A1. Every geometric sum of length at least two at 61 is 62
modulo 61². Its sixtieth power is therefore nontrivial modulo 61². The
prime-power factorization forces a prime with the same defect, occurring
with multiplicity indivisible by 61. At prime lengths above 13 the complete
sum is coprime to 65, so the prime belongs to every corresponding cofactor.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- The power sum at a component length. At prime length n this is Φ_n(61). -/
@[expose] def sixtyOneGeometricSum (n : ℕ) := ∑ i ∈ range n, (61:ℕ)^i

/-- A nontrivial power residue of a nonzero product occurs in one of its
full prime-power components, including that prime's actual multiplicity. -/
theorem residual_prime_power_not_one {R k m : ℕ} (pos : 0 < R)
    (nontriv : ¬ R^k ≡ 1 [MOD m]) :
    ∃ q ∈ R.primeFactors, ¬ (q^(R.factorization q))^k ≡ 1 [MOD m] := by
  by_contra! all
  have prod := Nat.ModEq.prod_one all
  rw [Finset.prod_pow] at prod
  have fact : (∏ q ∈ R.primeFactors, q^(R.factorization q)) = R := Nat.prod_factorization_pow_eq_self pos.ne'
  exact nontriv (fact ▸ prod)

/-- Only the constant and linear terms remain modulo 61². -/
theorem sixty_one_geometric_sum_mod_square {n : ℕ} (hn : 2 ≤ n) :
    sixtyOneGeometricSum n ≡ 62 [MOD 61^2] := by
  let k := n-2
  have size : n = k+1+1 := by dsimp [k]; omega
  unfold sixtyOneGeometricSum
  rw [size,geom_sum_succ,geom_sum_succ]
  generalize (∑ i ∈ range k, (61:ℕ)^i) = t
  rw [show 61*(61*t+1)+1 = 62 + t*61^2 by ring]
  simp [Nat.ModEq]

/-- At every length at least two, some prime divisor fails the sixtieth
power congruence modulo 61², and its multiplicity is indivisible by 61. -/
theorem sixty_one_geometric_sum_low_lift {n : ℕ} (hn : 2 ≤ n) :
    ∃ q ∈ (sixtyOneGeometricSum n).primeFactors,
      (¬q^60 ≡ 1 [MOD 61^2]) ∧ ¬61 ∣ (sixtyOneGeometricSum n).factorization q := by
  let G := sixtyOneGeometricSum n
  have remainder : G ≡ 62 [MOD 61^2] := sixty_one_geometric_sum_mod_square hn
  have pos : 0 < G := by
    by_contra! h
    have zero : G=0 := by omega
    rw [zero] at remainder
    exact (by decide : ¬0 ≡ 62 [MOD 61^2]) remainder
  have bad : ¬G^60 ≡ 1 [MOD 61^2] := fun unit =>
    (by decide +kernel : ¬62^60 ≡ 1 [MOD 61^2]) ((remainder.pow 60).symm.trans unit)
  obtain ⟨q,mem,low⟩ := residual_prime_power_not_one pos bad
  have prime := Nat.prime_of_mem_primeFactors mem
  have ne : q ≠ 61 := by
    rintro rfl
    have mod61 := remainder.of_dvd (by decide : 61 ∣ 61^2)
    change G%61=62%61 at mod61
    rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors mem)] at mod61
    contradiction
  have cop := ((Nat.coprime_primes prime (by decide : Nat.Prime 61)).mpr ne).pow_right 2
  refine ⟨q,mem,fun unit => low ?_,?_⟩
  · simpa only [← pow_mul,Nat.mul_comm 60,one_pow] using unit.pow (G.factorization q)
  · rintro ⟨t,e⟩
    have u := (Nat.ModEq.pow_totient cop).pow t
    rw [show Nat.totient (61^2) = 3660 by decide +kernel,← pow_mul,one_pow] at u
    apply low
    rw [← pow_mul,e,show 61*t*60 = 3660*t by ring]
    exact u

/-- Every fifth-power lift to the square is excluded by the sixtieth-power failure,
including in particular a supplier whose fifth power is one modulo 61¹⁸. -/
private theorem separate_supplier {q : ℕ} (prime : q.Prime) (bad : ¬q^60 ≡ 1 [MOD 61^2]) :
    (¬61^2 ∣ q^5-1) ∧ ∀ s : ℕ, 61^18 ∣ s^5-1 → q ≠ s := by
  have low : ¬61^2 ∣ q^5-1 := by
    intro dvd
    have h5 := ((Nat.modEq_iff_dvd' (Nat.one_le_pow 5 q prime.pos)).mpr dvd).symm
    exact bad (by simpa only [← pow_mul,one_pow] using h5.pow 12)
  exact ⟨low,fun _ high eq => low (eq ▸ (show 61^2 ∣ 61^18 by decide +kernel).trans high)⟩

/-- When the sum is coprime to 65, a prime of low lift is forced into the
cofactor at every multiple of the prescribed length, with no support bound. -/
theorem cofactor_geometric_sum_low_lift {v n : ℕ} (hv : 0 < v) (bal : 61*sigma 1 v=65*v)
    (hn : 2 ≤ n) (len : n ∣ v.factorization 61+1) (cop : (sixtyOneGeometricSum n).Coprime 65) :
    ∃ q ∈ v.primeFactors, q ∣ sixtyOneGeometricSum n ∧
      (¬q^60 ≡ 1 [MOD 61^2]) ∧ (¬61 ∣ (sixtyOneGeometricSum n).factorization q) ∧
      (¬61^2 ∣ q^5-1) ∧ ∀ s : ℕ, 61^18 ∣ s^5-1 → q ≠ s := by
  obtain ⟨q,mem,bad,mult⟩ := sixty_one_geometric_sum_low_lift hn
  have prime := Nat.prime_of_mem_primeFactors mem
  have div := Nat.dvd_of_mem_primeFactors mem
  have restore : n-1+1=n := by omega
  have qv := sixty_one_output_mem_of_length (e:=n-1) hv bal (restore.symm ▸ len) prime
    (cop.coprime_dvd_left div) (restore.symm ▸ div)
  exact ⟨q,qv,div,bad,mult,separate_supplier prime bad⟩

/-- The geometric sum at any prime length above 13 avoids both 5 and 13. -/
theorem sixty_one_prime_length_coprime_65 {n : ℕ} (prime : n.Prime) (lo : 13 < n) :
    (sixtyOneGeometricSum n).Coprime 65 := by
  apply Nat.Coprime.mul_right (m:=5) (n:=13)
  · apply Nat.Coprime.symm
    apply (Nat.prime_five.coprime_iff_not_dvd).mpr
    intro d
    have zero := OddPerfect.cast_geom_sum_zero (b:=61) (l:=n) d
    rw [show ((61:ℕ):ZMod 5)=1 by decide] at zero
    simp only [one_pow,Finset.sum_const,card_range,nsmul_eq_mul,mul_one] at zero
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_five prime).mp ((ZMod.natCast_eq_zero_iff n 5).mp zero)
    omega
  · apply Nat.Coprime.symm
    apply (show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr
    intro d
    have pow := OddPerfect.pow_eq_one_of_dvd_geom_sum (b:=61) (l:=n) d
    have ord : orderOf ((61:ℕ):ZMod 13) = 3 := orderOf_eq_prime (by decide) (by decide)
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (ord ▸ orderOf_dvd_of_pow_eq_one pow)
    omega

/-- At prime lengths above 61 the low-lift divisor has exact order n at
base 61. Such a prime differs from every eighteenth-lift supplier. -/
theorem cofactor_prime_length_low_lift {v n : ℕ} (hv : 0 < v) (bal : 61*sigma 1 v=65*v)
    (primeLen : n.Prime) (lo : 61 < n) (len : n ∣ v.factorization 61+1) :
    ∃ q ∈ v.primeFactors, q ∣ sixtyOneGeometricSum n ∧ orderOf (61:ZMod q)=n ∧
      n ∣ q-1 ∧ (¬q^60 ≡ 1 [MOD 61^2]) ∧ (¬61 ∣ (sixtyOneGeometricSum n).factorization q) ∧
      (¬61^2 ∣ q^5-1) ∧ ∀ s : ℕ, 61^18 ∣ s^5-1 → q ≠ s := by
  obtain ⟨q,mem,dvd,bad,mult,weak,sep⟩ := cofactor_geometric_sum_low_lift hv bal (by omega) len
    (sixty_one_prime_length_coprime_65 primeLen (by omega))
  let : Fact n.Prime := ⟨primeLen⟩
  have prime := Nat.prime_of_mem_primeFactors mem
  let : Fact q.Prime := ⟨prime⟩
  have pow := OddPerfect.pow_eq_one_of_dvd_geom_sum (b:=61) (l:=n) dvd
  have ne : ((61:ℕ):ZMod q) ≠ 1 := by
    intro ident
    have zero := OddPerfect.cast_geom_sum_zero (b:=61) (l:=n) dvd
    rw [ident] at zero
    simp only [one_pow,Finset.sum_const,card_range,nsmul_eq_mul,mul_one] at zero
    have same := (Nat.prime_dvd_prime_iff_eq prime primeLen).mp ((ZMod.natCast_eq_zero_iff n q).mp zero)
    have congr := (ZMod.natCast_eq_natCast_iff 61 1 q).mp (by simpa using ident)
    have div60 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 61)).mp congr.symm
    have := Nat.le_of_dvd (by decide : 0 < 61-1) div60
    omega
  have ord := orderOf_eq_prime pow ne
  have nonzero : ((61:ℕ):ZMod q) ≠ 0 := by
    intro zero
    rw [zero,zero_pow primeLen.ne_zero] at pow
    exact zero_ne_one pow
  exact ⟨q,mem,dvd,ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero,bad,mult,weak,sep⟩

/-- At prime length 233 the low-lift divisor has multiplicative order 233
at base 61 and must differ from every eighteenth-lift supplier. -/
theorem cofactor_length_233_low_lift {v : ℕ} (hv : 0 < v) (bal : 61*sigma 1 v=65*v)
    (len : 233 ∣ v.factorization 61+1) :
    ∃ q ∈ v.primeFactors, q ∣ sixtyOneGeometricSum 233 ∧ orderOf (61:ZMod q)=233 ∧
      233 ∣ q-1 ∧ (¬q^60 ≡ 1 [MOD 61^2]) ∧ (¬61 ∣ (sixtyOneGeometricSum 233).factorization q) ∧
      (¬61^2 ∣ q^5-1) ∧ ∀ s : ℕ, 61^18 ∣ s^5-1 → q ≠ s := by
  exact cofactor_prime_length_low_lift hv bal (by norm_num : Nat.Prime 233) (by decide) len

end OddPerfect.FiveThirds
