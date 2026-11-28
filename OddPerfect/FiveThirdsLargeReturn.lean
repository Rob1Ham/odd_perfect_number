module

public import OddPerfect.FiveThirdsReturnBudget
public import OddPerfect.FiveThirdsReturnOrders
public import OddPerfect.FiveThirdsReturnRoots
import Mathlib.Tactic.NormNum.Prime

/-!
# The large prime among eight residual bases

BRANCH_MAP: A1.
Closure: For each of the four candidate least primes and the established numerical
prefix bounds, exclude an eight-prime support whose largest base is at most 10³¹.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem base_copies_lt {p k : ℕ} (hp : p.Prime) (h : ¬ 21491^k ∣ p^10745 - 1) :
    (p^10745-1).factorization 21491 < k := by
  have hgt : 1 < p^10745 := one_lt_pow₀ hp.one_lt (by decide)
  exact lt_of_not_ge (fun hge => h (((by norm_num : Nat.Prime 21491).pow_dvd_iff_le_factorization
    (by omega : p^10745-1 ≠ 0)).mpr hge))

private def oneAtReturn (p : ℕ) : ℕ := if p%21491=1 then 1 else 0

/-- A residue-one source must omit itself from the length targets. -/
private theorem component_bound {u p baseCap targetCap : ℕ} (hu : u ≠ 0)
    (hsq : IsSquare u) (h : ResidualBalance u) (hp : p ∈ u.primeFactors)
    (hb : (p^10745-1).factorization 21491 ≤ baseCap)
    (ht : (u.primeFactors.filter (fun q => q%21491=1)).card ≤ targetCap) :
    (sigma 1 (p^u.factorization p)).factorization 21491 + oneAtReturn p ≤
      (if p%21491=1 then 0 else baseCap) + targetCap := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hlen := return_length_le_targets hu h hp
  by_cases h1 : p%21491=1
  · have hmem : p ∈ u.primeFactors.filter (fun q => q%21491=1) := mem_filter.mpr ⟨hp,h1⟩
    rw [card_erase_of_mem hmem] at hlen
    have hpos := card_pos.mpr ⟨p, hmem⟩
    rw [return_component_weight_of_one hprime h1, oneAtReturn, ite_eq_left h1, ite_eq_left h1]
    omega
  · have hn : p ∉ u.primeFactors.filter (fun q => q%21491=1) := by simp [h1]
    rw [erase_eq_of_notMem hn] at hlen
    have hw := return_component_weight_le hprime (Nat.isSquare_iff_even_factorization.mp hsq p hprime)
    simp only [oneAtReturn, ite_eq_right h1, Nat.add_zero]
    omega

set_option exponentiation.threshold 10745 in
/-- The six ordered bases outside 131 and 21491 are named from smallest to
largest. The least-prime list and the three smaller-base bounds are explicit
hypotheses. All component exponents are unrestricted. -/
theorem eight_prime_prefix_large_return {u a b c d x P : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (support : u.primeFactors = {131,21491,a,b,c,d,x,P})
    (ha : a ∈ ({29,41,47,53} : Finset ℕ))
    (hab : a<b) (hbc : b<c) (hcd : c<d) (hdx : d<x) (hxP : x<P)
    (hc : c<21491) (hd : d≤12000000) : 10^31 < P := by
  by_contra! hP
  let W := fun q => (sigma 1 (q^u.factorization q)).factorization 21491
  let J := oneAtReturn d + oneAtReturn x + oneAtReturn P
  have hall : ∀ q ∈ ({a,b,c,d,x,P} : Finset ℕ), q ∈ u.primeFactors := by
    intro q hq
    rw [support]
    exact mem_insert_of_mem (mem_insert_of_mem hq)
  have hpa : a ∈ u.primeFactors := hall a (by simp)
  have hpb : b ∈ u.primeFactors := hall b (by simp)
  have hpc : c ∈ u.primeFactors := hall c (by simp)
  have hpd : d ∈ u.primeFactors := hall d (by simp)
  have hpx : x ∈ u.primeFactors := hall x (by simp)
  have hpP : P ∈ u.primeFactors := hall P (by simp)
  have hnone (q : ℕ) (hq : q ∈ u.primeFactors) (hlt : q < 21491) : q%21491 ≠ 1 := by
    have := (Nat.prime_of_mem_primeFactors hq).one_lt
    rw [Nat.mod_eq_of_lt hlt]
    omega
  have hnA := hnone a hpa (by omega)
  have hnB := hnone b hpb (by omega)
  have hnC := hnone c hpc hc
  have ht : (u.primeFactors.filter (fun q => q%21491=1)).card ≤ J := by
    have sub : u.primeFactors.filter (fun q => q%21491=1) ⊆
        ({d,x,P} : Finset ℕ).filter (fun q => q%21491=1) := by
      intro q hq
      obtain ⟨hq, h1⟩ := mem_filter.mp hq
      apply mem_filter.mpr
      refine ⟨?_, h1⟩
      rw [support] at hq
      simp only [mem_insert, mem_singleton] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl | rfl | hh
      · norm_num at h1
      · norm_num at h1
      · exact (hnA h1).elim
      · exact (hnB h1).elim
      · exact (hnC h1).elim
      · exact hh
    apply (card_le_card sub).trans
    simp only [card_filter, J, oneAtReturn]
    rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]
    omega
  have small {q : ℕ} (hm : q ∈ u.primeFactors) (hle : q ≤ 12000000) :=
    component_bound hu hsq h hm (show (q^10745-1).factorization 21491 ≤ 2 from by
      have prime := Nat.prime_of_mem_primeFactors hm
      have := base_copies_lt prime (return_third_power_not_dvd prime.one_lt hle)
      omega) ht
  have large {q : ℕ} (hm : q ∈ u.primeFactors) (hle : q ≤ 10^31) :=
    component_bound hu hsq h hm (show (q^10745-1).factorization 21491 ≤ 8 from by
      have prime := Nat.prime_of_mem_primeFactors hm
      have := base_copies_lt prime (return_ninth_power_not_dvd prime.one_lt hle)
      omega) ht
  have wb := small hpb (by omega)
  have wc := small hpc (by omega)
  have wd := small hpd hd
  have wx := large hpx (by omega)
  have wp := large hpP hP
  have input_sum : 29 ≤ W b + W c + W d + W x + W P := by
    have sub : (u.primeFactors.erase 131).erase 21491 ⊆ ({a,b,c,d,x,P} : Finset ℕ) := by
      intro q hq
      obtain ⟨hneqR, hq⟩ := mem_erase.mp hq
      obtain ⟨hneqS, hq⟩ := mem_erase.mp hq
      simpa only [support, mem_insert, hneqR, hneqS, false_or] using hq
    have ht' : 29 ≤ ∑ q ∈ ({a,b,c,d,x,P} : Finset ℕ), W q :=
      (residual_return_demand hu hsq h hs).trans (sum_le_sum_of_subset sub)
    have hprime := Nat.prime_of_mem_primeFactors hpa
    have ha' : a ∈ ({29,41,47,53,131,21491} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton] at ha ⊢
      tauto
    have hzero : W a = 0 := Nat.factorization_eq_zero_of_not_dvd
      (return_nonsuppliers hprime (Nat.isSquare_iff_even_factorization.mp hsq a hprime) ha')
    rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_insert (by simp; omega),
      sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton, hzero] at ht'
    omega
  dsimp only [W] at input_sum
  dsimp only [J, oneAtReturn] at wb wc wd wx wp
  by_cases D : d%21491=1 <;> by_cases X : x%21491=1 <;> by_cases P1 : P%21491=1 <;>
    simp only [D, X, P1, hnB, hnC, ite_true, ite_false] at wb wc wd wx wp <;> omega

end OddPerfect.FiveThirds
