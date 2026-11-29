module

public import OddPerfect.FiveThirdsQuarticCompute
public import OddPerfect.FiveThirdsSuppliers
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The quartic block at the next residual base

BRANCH_MAP: ROOT (five-thirds).
Closure: When the exponent at x is four, its full divisor sum is a cofactor with
restricted prime support times at most three copies of y. These restrictions
make the finite cofactor enumeration exhaustive.
-/

public section

namespace OddPerfect.FiveThirds

open Finset ArithmeticFunction

private theorem quartic_sigma {x : ℕ} (hx : x.Prime) : sigma 1 (x^4) = prefixQuartic x := by
  rw [sigma_one_apply_prime_pow hx]
  simp [Finset.sum_range_succ, prefixQuartic]
  ring

private theorem quartic_prime_order {q x : ℕ} (hq : q.Prime) (hx : x.Prime)
    (h5 : q ≠ 5) (hd : q ∣ prefixQuartic x) : q ≠ x ∧ q%5=1 := by
  let : Fact q.Prime := ⟨hq⟩
  rw [←quartic_sigma hx, sigma_one_apply, dvd_sum_divisors_prime_pow_iff hx hq] at hd
  have hn : (x : ZMod q) ≠ 1 := by
    intro h
    rw [ite_eq_left h] at hd
    exact h5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp hd)
  rw [ite_eq_right hn] at hd
  have ho := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left
    (fun h => hn (orderOf_eq_one_iff.mp h))
  have hz : (x : ZMod q) ≠ 0 := by
    intro h
    rw [h,orderOf_zero] at ho
    contradiction
  have hpred := ZMod.orderOf_dvd_card_sub_one hz
  rw [ho] at hpred
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact hz (ZMod.natCast_self _)
  · have := hq.one_lt
    omega

private theorem cofactor_mod_three {M y k : ℕ} (hy : y%3=2) (hk : k≤3)
    (hprod : (M*y^k)%3=1) : M%3=2^k%3 := by
  have h : y ≡ 2 [MOD 3] := hy
  have he := (Nat.ModEq.refl M).mul (h.pow k)
  change (M*y^k)%3=(M*2^k)%3 at he
  have hm : (M*2^k)%3=1 := he.symm.trans hprod
  interval_cases k <;> norm_num at hm ⊢ <;> omega

/-- Every prime of the cofactor has residue one modulo five. Its 61-adic
valuation is at most three, and a positive power of y requires y = 11 modulo 30. -/
theorem prefix_quartic_shape {t u x y P : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,P})
    (hex : t.factorization x=4) (hxy : x<y) (hcap : x<25000000000) (hP : 10^85<P) :
    ∃ M k : ℕ, 0<M ∧ k≤3 ∧ prefixQuartic x=M*y^k ∧ M.factorization 61≤3 ∧
      (∀ q ∈ M.primeFactors, q ∈ ({61,131,251,5231,21491,u} : Finset ℕ) ∧ q%5=1) ∧
      (0<k → y%30=11) ∧ M%3=2^k%3 := by
  let Q := prefixQuartic x
  let M := ordCompl[y] Q
  let k := Q.factorization y
  have hxm : x ∈ t.primeFactors := by simp [hsupp]
  have hym : y ∈ t.primeFactors := by simp [hsupp]
  have hxp := Nat.prime_of_mem_primeFactors hxm
  have hyp := Nat.prime_of_mem_primeFactors hym
  have hQ : 0<Q := by dsimp [Q,prefixQuartic]; omega
  have hM : 0<M := Nat.ordCompl_pos _ hQ.ne'
  have hdecomp : Q=M*y^k := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self Q y).symm
  have hdiv : Q ∣ sigma 1 t := by
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht]
    have hh := dvd_prod_of_mem (fun p => sigma 1 (p^t.factorization p)) hxm
    rwa [hex,quartic_sigma hxp] at hh
  have hsize : Q < (x+1)^4 := by
    change prefixQuartic x < (x+1)^4
    have heq : (x+1)^4 = prefixQuartic x + 3*x^3 + 5*x^2 + 3*x := by unfold prefixQuartic; ring
    rw [heq]
    have := hxp.pos
    omega
  have hy4 := hsize.trans_le (Nat.pow_le_pow_left hxy 4)
  have hsmall : Q<P := (hsize.trans_le (Nat.pow_le_pow_left hcap 4)).trans
    ((by decide : 25000000000^4 < 10^85).trans hP)
  have hk : k≤3 := by
    by_contra! hbad
    have hd := (hyp.pow_dvd_iff_le_factorization hQ.ne').mpr hbad
    exact (Nat.not_le_of_lt hy4) (Nat.le_of_dvd hQ hd)
  have hfactors {q : ℕ} (hq : q.Prime) (hd : q ∣ Q) : q ≠ x ∧ q%5=1 := by
    have hne : q≠5 := by rintro rfl; exact residual_five_not_dvd_sigma ht h (hd.trans hdiv)
    exact quartic_prime_order hq hxp hne hd
  have avoid (q : ℕ) (hq : q.Prime) (hr : q%3=1) : ¬q ∣ t := by
    intro hd
    have h2 := hs q (Nat.mem_primeFactors.mpr ⟨hq,hd,ht⟩)
    omega
  have h61 := (residual_supply_valuations ht (avoid 13 (by decide) (by decide))
    (avoid 61 (by decide) (by decide)) h).2
  have hMdiv : M ∣ Q := Nat.ordCompl_dvd Q y
  have h61le := (Nat.factorization_le_iff_dvd hM.ne' (sigma_pos 1 _ ht).ne').mpr (hMdiv.trans hdiv) 61
  refine ⟨M,k,hM,hk,hdecomp,h61le.trans h61.le,?_,?_,?_⟩
  · intro q hq
    have qp := Nat.prime_of_mem_primeFactors hq
    have hqm := Nat.dvd_of_mem_primeFactors hq
    have hqQ := hqm.trans hMdiv
    obtain ⟨hne,h5⟩ := hfactors qp hqQ
    refine ⟨?_,h5⟩
    have hqy : q≠y := by rintro rfl; exact Nat.not_dvd_ordCompl hyp hQ.ne' hqm
    have hqP := (Nat.le_of_dvd hQ hqQ).trans_lt hsmall
    have htgt := qp.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right (hqQ.trans hdiv) (131*21491))
    rcases htgt with hrem|ht'
    · rcases qp.dvd_mul.mp hrem with h13|h61'
      · have hEq := (Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 13)).mp h13
        omega
      · have hEq := (Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 61)).mp (qp.dvd_of_dvd_pow h61')
        simp [hEq]
    · have hm := Nat.mem_primeFactors.mpr ⟨qp, ht', ht⟩
      rw [hsupp] at hm
      simp only [mem_insert,mem_singleton] at hm ⊢
      omega
  · intro hp
    have hdy : y ∣ Q := Nat.dvd_of_factorization_pos hp.ne'
    have h5 := (hfactors hyp hdy).2
    have h3 := hs y hym
    have h2 := Nat.odd_iff.mp (hyp.odd_of_ne_two (by have := hxp.two_le; omega))
    omega
  · have h3 : x ≡ 2 [MOD 3] := hs x hxm
    have hone := Nat.ModEq.refl (n:=3) 1
    have he := (((((h3.add hone).mul h3).add hone).mul (h3.pow 2)).add h3).add hone
    have hQ3 : Q%3=1 := he
    rw [hdecomp] at hQ3
    exact cofactor_mod_three (hs y hym) hk hQ3

end OddPerfect.FiveThirds
