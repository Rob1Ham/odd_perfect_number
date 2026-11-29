module

public import OddPerfect.FiveThirdsInertClosure
public import OddPerfect.FiveThirdsSupplierChainClosure
import all OddPerfect.FiveThirdsInertBalance
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.GCD.Basic

/-!
# Bounding square bases whose divisor sums are pure supplier powers

BRANCH_MAP: ROOT. Bound every two-high candidate for fixed exponent at 3 by
a computable function of that exponent, with unrestricted supplier, supplier
exponent and square support. This module bounds the exponents of the pure
supplier powers and their square bases.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- Each inert divisor of the candidate above 5 is supplied by the component
at 3 or the high supplier component. -/
private theorem inert_divisor_sources {N p x : ℕ} (c : FiveThirdsSupplierChain N p)
    (hx : x.Prime) (hlo : 5<x) (hin : x%3=2) (hxN : x∣N) :
    x∣sigma 1 (3^N.factorization 3) ∨ x∣sigma 1 (p^N.factorization p) := by
  have hxsum : x∣sigma 1 N := by
    rw [sigma_one_apply,(Nat.perfect_iff_sum_divisors_eq_two_mul c.perfect.2).mp c.perfect]
    exact dvd_mul_of_dvd_right hxN _
  rw [isMultiplicative_sigma.multiplicative_factorization _ c.perfect.2.ne'] at hxsum
  change x∣∏q∈N.primeFactors,sigma 1 (q^N.factorization q) at hxsum
  obtain ⟨q,hm,hq⟩ := (hx.prime.dvd_finsetProd_iff _).mp hxsum
  by_cases h3 : q=3
  · exact Or.inl (h3 ▸ hq)
  by_cases high : q=p
  · exact Or.inr (high ▸ hq)
  by_cases five : q=5
  · subst q
    rw [c.five,pow_one,show sigma 1 5=6 by decide] at hq
    have odd := hx.odd_of_ne_two (by omega)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hq).elim
  · have qp := Nat.prime_of_mem_primeFactors hm
    rw [c.square (Nat.dvd_of_mem_primeFactors hm) qp h3 five high] at hq
    exact (two_mod_three_not_dvd_square_sigma hx hin qp hq).elim

/-- A pure square source with exponent at least two lies at most at the
divisor sum of the component at 3. -/
theorem FiveThirdsSupplierChain.pure_square_base_le_three_sigma {N p x j : ℕ}
    (c : FiveThirdsSupplierChain N p) (hx : x.Prime) (hlo : 5<x) (hin : x%3=2)
    (hxN : x∣N) (hpure : x^2+x+1=p^j) (hj : 2≤j) :
    x≤sigma 1 (3^N.factorization 3) := by
  let L := N.factorization p+1
  have hL : 0<L := Nat.succ_pos _
  have hA : 0<sigma 1 (3^N.factorization 3) := sigma_pos 1 _ (by positivity)
  have px : p<x := by
    have ne : x≠p := by have := c.p15; omega
    by_contra! h
    have sq := Nat.pow_le_pow_left (by omega : x+1≤p) 2
    have upper := Nat.pow_le_pow_right c.pPrime.pos hj
    nlinarith
  by_cases ha : x∣sigma 1 (3^N.factorization 3)
  · exact Nat.le_of_dvd hA ha
  have hpout := (inert_divisor_sources c hx hlo hin hxN).resolve_left ha
  have vb := c.inert_component_balance hx hlo hin hpout
  rw [Nat.factorization_eq_zero_of_not_dvd ha,zero_add] at vb
  have xs : x^2 ∣ sigma 1 (p^N.factorization p) :=
    (hx.pow_dvd_iff_le_factorization (sigma_pos 1 _ (pow_ne_zero _ c.pPrime.ne_zero)).ne').mpr vb.ge
  have xpow : x^2∣p^L-1 := by
    rw [←geom_sum_mul_of_one_le c.pPrime.one_lt.le,←sigma_one_apply_prime_pow c.pPrime]
    exact dvd_mul_of_dvd_left xs _
  have nested : p^L-1 ∣ (p^j)^L-1 := by
    rw [←pow_mul]
    exact (Nat.pow_sub_one_dvd_pow_sub_one_iff c.pPrime.one_lt).mpr (dvd_mul_left L j)
  have zpos : 1<p^j := one_lt_pow₀ c.pPrime.one_lt (by omega)
  have sub : p^j-1=x*(x+1) := by rw [←hpure,Nat.add_sub_cancel]; ring
  have xroot : x∣p^j-1 := sub ▸ dvd_mul_right _ _
  have subval : (p^j-1).factorization x=1 := by
    have notNext : ¬x∣x+1 := fun h => hx.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl x)).mpr h)
    rw [sub,Nat.factorization_mul hx.ne_zero (by omega),Finsupp.add_apply,hx.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd notNext,add_zero]
  have powlo : 1<(p^j)^L := one_lt_pow₀ zpos hL.ne'
  have atLeast := (hx.pow_dvd_iff_le_factorization (by omega : (p^j)^L-1≠0)).mp (xpow.trans nested)
  rw [←geom_sum_mul_of_one_le zpos.le,Nat.factorization_mul (block_pos _ hL).ne'
    (by omega),Finsupp.add_apply,subval,geom_valuation_of_dvd_pred hx
      (hx.odd_of_ne_two (by omega)) zpos xroot hL] at atLeast
  have xlen : x∣L := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at atLeast
    omega
  have notOne : (p:ZMod x)≠1 := by
    intro hp1
    have h := congrArg ZMod.val hp1
    rw [ZMod.val_natCast,ZMod.val_one'' hx.ne_one,Nat.mod_eq_of_lt px] at h
    exact c.pPrime.ne_one h
  obtain ⟨t,hm,lt,_,_⟩ := c.inert_length_terminal hx hlo hin xlen notOne
  exact lt.le.trans (Nat.le_of_dvd hA (Nat.dvd_of_mem_primeFactors (mem_filter.mp hm).1))

/-- A pure high-supplier output has exponent between one and the integer
part of one quarter of the exponent at 3. -/
theorem FiveThirdsSupplierChain.pure_square_exponent_bounds {N p x j : ℕ}
    (c : FiveThirdsSupplierChain N p) (hx : x.Prime) (hlo : 5<x) (hin : x%3=2)
    (hxN : x∣N) (hpure : x^2+x+1=p^j) : 1≤j ∧ j≤N.factorization 3/4 := by
  have hj : 1≤j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at hpure
    omega
  refine ⟨hj,?_⟩
  by_cases small : j=1
  · have := c.three
    omega
  let E := N.factorization 3
  let A := sigma 1 (3^E)
  have xa : x≤A := c.pure_square_base_le_three_sigma hx hlo hin hxN hpure (by omega)
  have twice : A*2+1=3^(E+1) := by
    dsimp only [A]
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    exact geom_sum_mul_add 2 (E+1)
  have upper : x+1≤3^(E+1) := by omega
  have size : (3^8)^j < 3^((E+1)*2) := calc
    (3^8)^j < p^j := pow_lt_pow_left₀ (by have := c.supplier_gt_ten_thousand; omega) (by positivity) (by omega)
    _ ≤ (x+1)^2 := by rw [←hpure]; nlinarith
    _ ≤ 3^((E+1)*2) := by rw [pow_mul]; exact Nat.pow_le_pow_left upper 2
  rw [←pow_mul] at size
  have exp : 8*j<(E+1)*2 := by
    by_contra! h
    exact size.not_ge (Nat.pow_le_pow_right (by decide) h)
  change j≤E/4
  omega

end OddPerfect.FiveThirds
