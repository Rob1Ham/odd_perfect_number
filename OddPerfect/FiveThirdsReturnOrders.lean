module

public import OddPerfect.FiveThirdsSuppliers
public import OddPerfect.Primitive
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Return lengths at 21491

BRANCH_MAP: A1.
Closure: Exclude a long supplier length by forcing more distinct residual primes
one modulo 21491, or a larger residual prime, than the proposed support permits.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem returnPrime : Nat.Prime 21491 := by norm_num

/-- A power of 21491 in a component length requires a different prime of
the residual cofactor at each primitive order. -/
private theorem target_of_return_power {u p : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hp : p ∈ u.primeFactors) {i : ℕ} (hlen : 21491^(i+1) ∣ u.factorization p+1) :
    ∃ q ∈ u.primeFactors.erase p, orderOf (p : ZMod q) = 21491^(i+1) ∧
      21491^(i+1) ∣ q-1 := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  obtain ⟨q, hq, ho, hpred⟩ := exists_prime_order_prime_pow hp'.one_lt returnPrime (by decide) i
  let : Fact q.Prime := ⟨hq⟩
  have hgt : 1 < (21491:ℕ)^(i+1) := one_lt_pow₀ returnPrime.one_lt (Nat.succ_ne_zero i)
  have hne : (p : ZMod q) ≠ 1 := by intro H; rw [H, orderOf_one] at ho; omega
  have hd : q ∣ sigma 1 (p^u.factorization p) := by
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp' hq, ite_eq_right hne, ho]
    exact hlen
  have hout : q ∣ sigma 1 u := hd.trans (by
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hu]
    exact dvd_prod_of_mem _ hp)
  have hmod := (dvd_pow_self 21491 (Nat.succ_ne_zero i)).trans hpred
  have hbig := Nat.le_of_dvd (show 0<q-1 by have := hq.one_lt; omega) hmod
  have haway : ¬ q ∣ 13*61^3 := by
    intro hb
    rcases hq.dvd_mul.mp hb with h13 | h61
    · have := Nat.le_of_dvd (by decide : 0<13) h13; omega
    · have := Nat.le_of_dvd (by decide : 0<61) (hq.dvd_of_dvd_pow h61); omega
  have hqu := (hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hout (131*21491))).resolve_left haway
  have hqp : q ≠ p := by
    rintro rfl
    rw [ZMod.natCast_self, orderOf_zero] at ho
    omega
  exact ⟨q,mem_erase.mpr ⟨hqp,Nat.mem_primeFactors.mpr ⟨hq,hqu,hu⟩⟩,ho,hpred⟩

/-- Counts distinct eligible targets and excludes the source from that count. -/
theorem return_length_le_targets {u p : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hp : p ∈ u.primeFactors) :
    (u.factorization p+1).factorization 21491 ≤
      ((u.primeFactors.filter (fun q => q%21491=1)).erase p).card := by
  classical
  let T := (u.primeFactors.filter (fun q => q%21491=1)).erase p
  let orders := T.image (fun q => orderOf (p : ZMod q))
  have hcount : (range ((u.factorization p+1).factorization 21491)).card ≤ orders.card := by
    apply card_le_card_of_injOn (fun i : ℕ => 21491^(i+1))
    · intro i hi
      have hl := (returnPrime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr (mem_range.mp hi)
      obtain ⟨q,hq,ho,hpred⟩ := target_of_return_power hu h hp hl
      have hmod := (dvd_pow_self 21491 (Nat.succ_ne_zero i)).trans hpred
      have hq' := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).one_lt
      exact mem_image.mpr ⟨q,mem_erase.mpr ⟨(mem_erase.mp hq).1,
        mem_filter.mpr ⟨mem_of_mem_erase hq, by omega⟩⟩,ho⟩
    · intro i _ j _ heq
      exact Nat.succ.inj (Nat.pow_right_injective (by decide : 2≤21491) heq)
  simpa [T,orders] using hcount.trans card_image_le

/-- A bounded support cannot realize the order 21491³. -/
theorem return_length_le_two {u p : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hp : p ∈ u.primeFactors) (hbound : ∀ q ∈ u.primeFactors, q ≤ 7000000000000) :
    (u.factorization p+1).factorization 21491 ≤ 2 := by
  by_contra! hlen
  have hd : 21491^(2+1) ∣ u.factorization p+1 :=
    (returnPrime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr hlen
  obtain ⟨q,hq,_,hpred⟩ := target_of_return_power hu h hp hd
  have hmem := mem_of_mem_erase hq
  have hq' := (Nat.prime_of_mem_primeFactors hmem).one_lt
  have upper := hbound q hmem
  have lower := Nat.le_of_dvd (show 0<q-1 by omega) hpred
  norm_num at lower
  omega

/-- At a base one modulo 21491, all of its contribution comes from the length. -/
theorem return_component_weight_of_one {p e : ℕ} (hp : p.Prime) (h1 : p%21491=1) :
    (sigma 1 (p^e)).factorization 21491 = (e+1).factorization 21491 :=
  sigma_factorization_of_dvd_pred returnPrime (by decide) hp (by have := hp.one_lt; omega)

/-- Every divisor sum of an even prime power contributes at most the valuation
of the odd-order root at its base plus the valuation of its length. -/
theorem return_component_weight_le {p e : ℕ} (hp : p.Prime) (he : Even e) :
    (sigma 1 (p^e)).factorization 21491 ≤ (p^10745-1).factorization 21491 +
      (e+1).factorization 21491 := by
  let : Fact (Nat.Prime 21491) := ⟨returnPrime⟩
  by_cases h1 : p%21491=1
  · rw [return_component_weight_of_one hp h1]
    omega
  by_cases hsup : 21491 ∣ sigma 1 (p^e)
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd hsup]
    exact Nat.zero_le _
  have hne : (p : ZMod 21491) ≠ 1 := by
    intro H
    have hv := congrArg ZMod.val H
    rw [ZMod.val_natCast] at hv
    exact h1 hv
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp returnPrime, ite_eq_right hne] at hsup
  have hzero : (p : ZMod 21491) ≠ 0 := by
    intro H
    rw [H, orderOf_zero, zero_dvd_iff] at hsup
    omega
  have ho : Odd (e+1) := he.add_one
  have hodd := ho.of_dvd_nat hsup
  have hgroup : orderOf (p : ZMod 21491) ∣ 2*10745 := ZMod.orderOf_dvd_card_sub_one hzero
  have hh := hodd.coprime_two_right.dvd_of_dvd_mul_left hgroup
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hh
  have hcon : p^10745 ≡ 1 [MOD 21491] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow, Nat.cast_one] using hpow)
  have hgt : 1 < p^10745 := one_lt_pow₀ hp.one_lt (by decide)
  have hroot := (Nat.modEq_iff_dvd' hgt.le).mp hcon.symm
  have hnd : ¬21491 ∣ p^10745 := by
    intro hd
    have hs := Nat.dvd_sub hd hroot
    rw [show p^10745-(p^10745-1)=1 by omega] at hs
    exact returnPrime.not_dvd_one hs
  have hv := Nat.multiplicity_pow_sub_pow (by decide : Odd 21491) hgt hroot hnd
    (n:=e+1) (Nat.succ_ne_zero e)
  simp only [one_pow,Nat.multiplicity_eq_factorization returnPrime] at hv
  have hgeo : sigma 1 (p^e) * (p-1) = p^(e+1)-1 := by
    rw [sigma_one_apply_prime_pow hp]
    exact geom_sum_mul_of_one_le hp.one_lt.le _
  have hdvd : sigma 1 (p^e) ∣ (p^10745)^(e+1)-1 := by
    rw [← pow_mul]
    exact (hgeo ▸ dvd_mul_right (sigma 1 (p^e)) (p-1)).trans
      (Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_left _ _))
  have hbig := one_lt_pow₀ hgt (Nat.succ_ne_zero e)
  have hvle := (Nat.factorization_le_iff_dvd (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'
    (Nat.ne_of_gt (Nat.sub_pos_of_lt hbig))).mpr hdvd 21491
  rwa [hv] at hvle

end OddPerfect.FiveThirds
