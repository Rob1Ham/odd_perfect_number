module

public import OddPerfect.FiveThirdsSuppliers
public import OddPerfect.FiveThirdsLengths
import Mathlib.FieldTheory.Finite.Basic

/-!
# The three copies of 61 in Cohen's fourth-power branch

BRANCH_MAP: A1.
Closure: use exact valuations of individual prime-power divisor sums to exclude
configurations that necessarily exceed or miss the total of three copies of 61.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- The 61-adic contribution of a component with prime base `p` and length
`L` prime to 12. The second case includes repeated lifts of a fifth root. -/
@[expose] def sixtyOneWeight (p L : ℕ) : ℕ :=
  if 61 ∣ p-1 then L.factorization 61
  else if 5 ∣ L ∧ 61 ∣ p^5-1 then (p^5-1).factorization 61 + L.factorization 61
  else 0

private theorem five_lte {p e : ℕ} (hp : p.Prime) (hne : ¬61 ∣ p-1)
    (hlen : 5 ∣ e+1) (hroot : 61 ∣ p^5-1) :
    (sigma 1 (p^e)).factorization 61 = (p^5-1).factorization 61 + (e+1).factorization 61 := by
  have h61 : Nat.Prime 61 := by decide
  let : Fact (Nat.Prime 61) := ⟨h61⟩
  obtain ⟨k, hk⟩ := hlen
  have hk0 : k ≠ 0 := by omega
  have hp5 := one_lt_pow₀ hp.one_lt (by decide : 5 ≠ 0)
  have ha : ¬61 ∣ p^5 := by
    intro hd
    have hs := Nat.dvd_sub hd hroot
    rw [show p^5-(p^5-1) = 1 by omega] at hs
    exact h61.not_dvd_one hs
  have hv := Nat.multiplicity_pow_sub_pow (by decide : Odd 61) hp5 hroot ha (n := k) hk0
  simp only [one_pow, Nat.multiplicity_eq_factorization h61] at hv
  have hgeo : sigma 1 (p^e) * (p-1) = (p^5)^k-1 := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_lt.le, ← pow_mul, hk]
  rw [← hgeo, Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'
    (by have := hp.one_lt; omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hne,
    add_zero] at hv
  simpa [hk, Nat.factorization_mul (by decide : 5 ≠ 0) hk0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬61 ∣ 5)] using hv

/-- An order-five supplier receives the contribution of the base and of the
length. A base one modulo 61 receives only the length contribution. -/
theorem sixty_one_component_weight {p e : ℕ} (hp : p.Prime) (hc : Nat.Coprime 12 (e+1)) :
    (sigma 1 (p^e)).factorization 61 = sixtyOneWeight p (e+1) := by
  let : Fact (Nat.Prime 61) := ⟨by decide⟩
  by_cases h1 : 61 ∣ p-1
  · simpa [sixtyOneWeight, h1] using sigma_factorization_of_dvd_pred (by decide : Nat.Prime 61)
      (by decide) hp (a := e) h1
  by_cases h5 : 5 ∣ e+1 ∧ 61 ∣ p^5-1
  · simpa [sixtyOneWeight, h1, h5] using five_lte hp h1 h5.1 h5.2
  rw [sixtyOneWeight, ite_eq_right h1, ite_eq_right h5]
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have hz : (p : ZMod 61) ≠ 1 := by
    intro he
    have hcon := (ZMod.natCast_eq_natCast_iff p 1 61).mp (by simpa using he)
    exact h1 ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hcon.symm)
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp (by decide), ite_eq_right hz] at hd
  have hnz : (p : ZMod 61) ≠ 0 := by
    intro he
    rw [he, orderOf_zero, zero_dvd_iff] at hd
    omega
  have hdiv : orderOf (p : ZMod 61) ∣ 5 := (hc.coprime_dvd_right hd).symm.dvd_of_dvd_mul_left
    (show _ ∣ 12*5 from ZMod.orderOf_dvd_card_sub_one hnz)
  have ho := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdiv).resolve_left
    (fun h => hz (orderOf_eq_one_iff.mp h))
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hdiv
  have hcon := (ZMod.natCast_eq_natCast_iff (p^5) 1 61).mp (by simpa using hpow)
  exact h5 ⟨ho ▸ hd, (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp hcon.symm⟩

/-- Exact budget for all suppliers, whether they are separate from the unique
13 supplier or coincide with it. -/
theorem residual_sixty_one_budget {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q % 3 = 2) :
    ∑ p ∈ u.primeFactors, sixtyOneWeight p (u.factorization p + 1) = 3 := by
  have avoid {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1) : ¬q ∣ u := by
    intro hd
    have := hs q (Nat.mem_primeFactors.mpr ⟨hq, hd, hu⟩)
    omega
  have hsum := (residual_supply_valuations hu (avoid (by decide) (by decide))
    (avoid (by decide) (by decide)) h).2
  have hpos (p : ℕ) (hp : p ∈ u.primeFactors) : sigma 1 (p ^ u.factorization p) ≠ 0 :=
    (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'
  rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu] at hsum
  change (∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p)).factorization 61 = 3 at hsum
  rw [Nat.factorization_prod_apply hpos] at hsum
  rw [← hsum]
  refine sum_congr rfl (fun p hp => ?_)
  have hprime := Nat.prime_of_mem_primeFactors hp
  have he := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq p hprime)
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ u.factorization p + 1)
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr (three_not_dvd_residual_length hu h hs hp)
  exact (sixty_one_component_weight hprime ((h2.mul_left h2).mul_left h3)).symm

/-- No group of residual sources can require more than three copies of 61. -/
theorem residual_supplier_subset_le_three {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q % 3 = 2)
    {S : Finset ℕ} (hS : S ⊆ u.primeFactors) :
    ∑ p ∈ S, sixtyOneWeight p (u.factorization p + 1) ≤ 3 :=
  (sum_le_sum_of_subset hS).trans (residual_sixty_one_budget hu hsq h hs).le

/-- A nontrivial fifth root already lifted modulo 61⁴ cannot supply through
a length divisible by five, for any exponent or number of other suppliers. -/
theorem residual_excludes_fourth_lift {u p : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q % 3 = 2)
    (hp : p ∈ u.primeFactors) (hne : ¬61 ∣ p-1) (hfour : 61^4 ∣ p^5-1) :
    ¬5 ∣ u.factorization p + 1 := by
  intro hl
  have hle := residual_supplier_subset_le_three hu hsq h hs (singleton_subset_iff.mpr hp)
  have hbase : 61 ∣ p^5-1 := (dvd_pow_self 61 (by decide : 4 ≠ 0)).trans hfour
  simp [sixtyOneWeight, hne, hl, hbase] at hle
  have hg := one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp).one_lt (by decide : 5 ≠ 0)
  have hv := ((by decide : Nat.Prime 61).pow_dvd_iff_le_factorization (by omega : p^5-1 ≠ 0)).mp hfour
  omega

/-- The four nontrivial fifth roots modulo 61⁴ all exclude
the same length class. The residues apply to arbitrarily large bases. -/
theorem residual_excludes_four_lift_classes {u p : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q % 3 = 2) (hp : p ∈ u.primeFactors)
    (hc : p % 61^4 ∈ ({5780052,11381938,12086072,12289460} : Finset ℕ)) :
    ¬5 ∣ u.factorization p + 1 := by
  have check (r : ℕ) (hr : p ≡ r [MOD 61^4]) (hn : ¬r ≡ 1 [MOD 61])
      (hf : r^5 ≡ 1 [MOD 61^4]) : ¬5 ∣ u.factorization p + 1 := by
    have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    apply residual_excludes_fourth_lift hu hsq h hs hp
    · intro hd
      exact hn ((hr.of_dvd (by decide : 61 ∣ 61^4)).symm.trans
        ((Nat.modEq_iff_dvd' hp1).mpr hd).symm)
    · exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)).mp
        ((hr.pow 5).trans hf).symm
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with h1 | h2 | h3 | h4
  · exact check 5780052 h1 (by decide) (by decide)
  · exact check 11381938 h2 (by decide) (by decide)
  · exact check 12086072 h3 (by decide) (by decide)
  · exact check 12289460 h4 (by decide) (by decide)

/-- Two distinct components cannot both contribute at least two copies of 61. -/
theorem residual_two_heavy_suppliers_eq {u p q : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ r ∈ u.primeFactors, r % 3 = 2)
    (hp : p ∈ u.primeFactors) (hq : q ∈ u.primeFactors)
    (wp : 2 ≤ sixtyOneWeight p (u.factorization p + 1))
    (wq : 2 ≤ sixtyOneWeight q (u.factorization q + 1)) : p = q := by
  by_contra hne
  have hsub : ({p,q} : Finset ℕ) ⊆ u.primeFactors := by
    intro t ht
    rcases (show t = p ∨ t = q by simpa using ht) with rfl | rfl
    · exact hp
    · exact hq
  have hle := residual_supplier_subset_le_three hu hsq h hs hsub
  simp [hne] at hle
  omega

end OddPerfect.FiveThirds
