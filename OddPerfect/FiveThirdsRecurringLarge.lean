module

public import OddPerfect.FiveThirdsRecurringPrefix
import OddPerfect.FiveThirdsLengthThirtyOne
import all OddPerfect.FiveThirdsLargeReturn
import all OddPerfect.FiveThirdsPrefixValuations

/-!
# The size of the largest recurring component

BRANCH_MAP: ROOT (five-thirds).
Closure: The 21491-adic residual demand forces a high power in the largest
component. Its length is 35, so a finite orbit modulo that power supplies
the large-prime lower bound in the recurring-support interval exclusions.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset Mathlib.Tactic.Primality

private theorem not_dvd_of_powMod {m z n : ℕ} (hm : 1 < m) (hz : 0 < z) (hval : powMod z n m ≠ 1) :
    ¬m ∣ z^n-1 := by
  intro hd
  have hmod : 1 ≡ z^n [MOD m] := (Nat.modEq_iff_dvd' (Nat.one_le_pow n z hz)).mpr hd
  apply hval
  rw [powMod_def,show z^n%m=1%m from hmod.symm,Nat.mod_eq_of_lt hm]

private theorem return_5231_base : (5231^10745-1).factorization 21491 ≤ 1 :=
  Nat.le_of_lt_succ (base_copies_lt (by norm_num : Nat.Prime 5231)
    (not_dvd_of_powMod (by decide) (by decide) (by decide +kernel : powMod 5231 10745 (21491^2) ≠ 1)))

private theorem return_targets {t u x y p : ℕ}
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p})
    (hu : u%21491 ≠ 1) (hxy : x<y) (hyp : y<p) :
    (t.primeFactors.filter (fun q => q%21491=1)).card ≤ oneAtReturn x + oneAtReturn y + oneAtReturn p := by
  have sub : t.primeFactors.filter (fun q => q%21491=1) ⊆
      ({x,y,p} : Finset ℕ).filter (fun q => q%21491=1) := by
    intro q hq
    obtain ⟨hm,h1⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨?_,h1⟩
    rw [hsupp] at hm
    simp only [mem_insert,mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | hm
    all_goals first | exact hm | exact (hu h1).elim | norm_num at h1
  apply (card_le_card sub).trans
  simp only [card_filter,oneAtReturn]
  rw [sum_insert (by simp; omega),sum_insert (by simp; omega),sum_singleton]
  omega

private theorem return_sum {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (hux : u<x) (hxy : x<y) (hyp : y<p) :
    let w := fun q => (sigma 1 (q^t.factorization q)).factorization 21491
    51 ≤ w 5231 + (w u + (w x + (w y + w p))) := by
  let w := fun q => (sigma 1 (q^t.factorization q)).factorization 21491
  have card : t.primeFactors.card ≤ 9 := by
    have eqn : t.primeFactors = ([131,21491,29,251,5231,u,x,y,p] : List ℕ).toFinset := by simpa using hsupp
    rw [eqn]; exact ([131,21491,29,251,5231,u,x,y,p] : List ℕ).toFinset_card_le
  have sub : (t.primeFactors.erase 131).erase 21491 ⊆ ({29,251,5231,u,x,y,p} : Finset ℕ) := by
    intro q hq
    obtain ⟨hR,hq⟩ := mem_erase.mp hq
    obtain ⟨h131,hq⟩ := mem_erase.mp hq
    simpa only [hsupp,mem_insert,hR,h131,false_or] using hq
  have demand : 51 ≤ ∑ q ∈ ({29,251,5231,u,x,y,p} : Finset ℕ),w q :=
    (residual_return_demand_fifty_one ht hsq h hs card).trans (sum_le_sum_of_subset sub)
  have nonsupply {q : ℕ} (hq : q.Prime) (hn : ¬(q : ZMod 21491)^10745 = 1) : w q=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hn
      (return_supplier_half_power hq (Nat.isSquare_iff_even_factorization.mp hsq q hq) hd))
  have A := nonsupply (by decide : Nat.Prime 29) (by decide)
  have B := nonsupply (by norm_num : Nat.Prime 251) (by decide)
  repeat rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega)] at demand
  rwa [sum_singleton,A,B,zero_add,zero_add] at demand

set_option exponentiation.threshold 10745 in
/-- In the ordered recurring support the largest component supplies at least 37 copies of 21491. -/
theorem recurring_prefix_large_return_power {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u < x) (hxy : x < y) (hyp : y < p)
    (hx : 5000000000 ≤ x) (hx' : x < 25000000000) : 21491^37 ∣ sigma 1 (p^34) := by
  obtain ⟨hc,yhi,ep,_⟩ := recurring_prefix_exponent_and_bounds ht hsq h hs hsupp hu huR hux hxy hyp hx hx'
  obtain ⟨ulo,uhi,_,umod⟩ := mem_prefixCandidates_iff.mp hc
  have unot : u%21491 ≠ 1 := by omega
  have targets := return_targets hsupp unot hxy hyp
  let w := fun q => (sigma 1 (q^t.factorization q)).factorization 21491
  let J := oneAtReturn x + oneAtReturn y + oneAtReturn p
  have weight {q n : ℕ} (hm : q ∈ t.primeFactors) (hb : (q^10745-1).factorization 21491 ≤ n) :
      w q + oneAtReturn q ≤ (if q%21491=1 then 0 else n) + J :=
    component_bound ht hsq h hm hb targets
  have ub {q k : ℕ} (hm : q ∈ t.primeFactors) (hd : ¬ 21491^(k+1) ∣ q^10745-1) :
      (q^10745-1).factorization 21491 ≤ k :=
    Nat.le_of_lt_succ (base_copies_lt (Nat.prime_of_mem_primeFactors hm) hd)
  have U : u ∈ t.primeFactors := by simp [hsupp]
  have X : x ∈ t.primeFactors := by simp [hsupp]
  have Y : y ∈ t.primeFactors := by simp [hsupp]
  have P : p ∈ t.primeFactors := by simp [hsupp]
  have w0 := weight (by simp [hsupp]) return_5231_base
  have wu := weight U (ub (k:=2) U (return_third_power_not_dvd (by omega) (by omega)))
  have wx := weight X (ub (k:=3) X (return_fourth_power_not_dvd (by omega) (by omega)))
  have wy := weight Y (ub (k:=8) Y (return_ninth_power_not_dvd (by omega) (by omega)))
  have hd := return_sum ht hsq h hs hsupp hu hux hxy hyp
  change 51 ≤ w 5231 + (w u + (w x + (w y + w p))) at hd
  have wpzero (hp1 : p%21491=1) : w p=0 := by
    change (sigma 1 (p^t.factorization p)).factorization 21491 = 0
    rw [return_component_weight_of_one (Nat.prime_of_mem_primeFactors P) hp1,ep]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  have total : 37 ≤ w p := by
    dsimp only [J,oneAtReturn] at w0 wu wx wy
    by_cases X1 : x%21491=1 <;> by_cases Y1 : y%21491=1 <;> by_cases P1 : p%21491=1 <;>
      simp only [X1,Y1,P1,unot,show ¬5231%21491=1 by decide,ite_true,ite_false] at w0 wu wx wy <;>
      omega
  apply (show Nat.Prime 21491 by norm_num).pow_dvd_iff_le_factorization
    (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors P).ne_zero)).ne' |>.mpr
  simpa only [w,ep] using total

set_option maxRecDepth 4000 in
private theorem large_orbit :
    orbitCertificate (21491^37)
      19102002285608249097882348066282964011197129347773029574561073277181870519993448488512562639705966946353087212120942714490210872441692680453413976058697654614388
      35 2 (10^158) (fun _ => true) = true := by
  decide +kernel

/-- The roots required by the residual return demand force the largest prime above 10¹⁵⁸. -/
theorem recurring_prefix_large_prime {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u < x) (hxy : x < y) (hyp : y < p)
    (hx : 5000000000 ≤ x) (hx' : x < 25000000000) : 10^158 < p := by
  have hm : p ∈ t.primeFactors := by simp [hsupp]
  have hpp := Nat.prime_of_mem_primeFactors hm
  have hd := recurring_prefix_large_return_power ht hsq h hs hsupp hu huR hux hxy hyp hx hx'
  have hgeom : sigma 1 (p^34) * (p-1) = p^35-1 := by
    rw [sigma_one_apply_prime_pow hpp]
    exact geom_sum_mul_of_one_le hpp.one_lt.le 35
  have hroot : 21491^37 ∣ p^35-1 := hgeom ▸ dvd_mul_of_dvd_left hd _
  let := ZMod.isCyclic_units_of_prime_pow 21491 (by norm_num) (by decide) 37
  by_contra! hbound
  exact exclude_root (by decide) (by decide) hpp.one_lt (by omega) hbound (fun _ => true) rfl
    large_orbit hroot

end OddPerfect.FiveThirds
