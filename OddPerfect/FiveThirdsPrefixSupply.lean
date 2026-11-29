module

public import OddPerfect.FiveThirdsSuppliers
import OddPerfect.FiveThirdsOrderBlocks
import Mathlib.Tactic.NormNum.Prime
import Mathlib.FieldTheory.Finite.Basic

/-!
# Supply at 29 and 251 from a common component

BRANCH_MAP: ROOT (five-thirds).

Closure: When the largest residual component must supply 29 and 251, their
multiplicative orders constrain its length at 7 and 5. The exact residual
valuations express these demands in terms of contributions from the other bases.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private theorem prime251 : Nat.Prime 251 := by norm_num

private theorem prefix_order_bounds {p q a b e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : (p : ZMod q) ≠ 1) (hs : q ∣ sigma 1 (p^e)) (hg : q-1 = a*b)
    (hc : a.Coprime (e+1)) : orderOf (p : ZMod q) ∣ b ∧ orderOf (p : ZMod q) ∣ e+1 := by
  let : Fact q.Prime := ⟨hq⟩
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp hq, ite_eq_right hn] at hs
  have hz : (p : ZMod q) ≠ 0 := by
    intro h
    rw [h, orderOf_zero, zero_dvd_iff] at hs
    omega
  have hd := ZMod.orderOf_dvd_card_sub_one hz
  rw [hg] at hd
  exact ⟨(hc.coprime_dvd_right hs).symm.dvd_of_dvd_mul_left hd, hs⟩

private theorem prefix_nontrivial_order {p q f a k e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hf : f.Prime)
    (hgroup : q-1 = a*f^k) (hc : a.Coprime (e+1))
    (hn : p%q ≠ 1) (hs : q ∣ sigma 1 (p^e)) : f ∣ e+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hne : (p : ZMod q) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    exact hn hv
  obtain ⟨hpow, hlen⟩ := prefix_order_bounds hp hq hne hs hgroup hc
  obtain ⟨j, _, heq⟩ := (Nat.dvd_prime_pow hf).mp hpow
  have hj : j ≠ 0 := by
    rintro rfl
    exact hne (orderOf_eq_one_iff.mp (by simpa using heq))
  exact (dvd_pow_self f hj).trans (heq ▸ hlen)

private theorem prefix_supply_lengths {p e : ℕ} (hp : p.Prime) (he : Even e)
    (h29 : 29 ∣ sigma 1 (p^e)) (h251 : 251 ∣ sigma 1 (p^e)) :
    (7 ∣ e+1 ∨ 29 ∣ e+1) ∧ (5 ∣ e+1 ∨ 251 ∣ e+1) := by
  have hpar := Nat.even_iff.mp he
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ e+1)
  constructor
  · by_cases h1 : p%29 = 1
    · right
      have hz : (p : ZMod 29) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff p 1 29).mpr h1
      rwa [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp (by decide), ite_eq_left hz] at h29
    · exact .inl (prefix_nontrivial_order (a:=4) (k:=1) hp (by decide) (by decide)
        (by decide) (hc.mul_left hc) h1 h29)
  · by_cases h1 : p%251 = 1
    · right
      have hz : (p : ZMod 251) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff p 1 251).mpr h1
      rwa [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp prime251, ite_eq_left hz] at h251
    · exact .inl (prefix_nontrivial_order (a:=2) (k:=3) hp prime251 (by decide)
        (by decide) hc h1 h251)

/-- Positive supply at both specified primes forces 35 in the length of an
even-exponent component when its base avoids one in each residue field. -/
theorem prefix_length_dvd_of_supplies {p e : ℕ} (hp : p.Prime) (he : Even e)
    (h29 : 29 ∣ sigma 1 (p^e)) (h251 : 251 ∣ sigma 1 (p^e))
    (hn29 : p%29 ≠ 1) (hn251 : p%251 ≠ 1) : 35 ∣ e+1 := by
  have hpar := Nat.even_iff.mp he
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ e+1)
  have h7 := prefix_nontrivial_order (f:=7) (a:=4) (k:=1) hp (by decide) (by decide)
    (by decide) (hc.mul_left hc) hn29 h29
  have h5 := prefix_nontrivial_order (f:=5) (a:=2) (k:=3) hp prime251 (by decide)
    (by decide) hc hn251 h251
  exact (by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5 h7

/-- The total valuation at an unremoved target is its exponent in the residual
factor. This includes both 29 and 251, without a bound on the support. -/
theorem residual_prefix_supply_budget {t q : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hq : q = 29 ∨ q = 251) :
    (∑ r ∈ t.primeFactors, (sigma 1 (r^t.factorization r)).factorization q) = t.factorization q := by
  have hA : ¬ q ∣ 131*21491 := by rcases hq with rfl|rfl <;> decide
  have hB : ¬ q ∣ 13*61^3 := by rcases hq with rfl|rfl <;> decide
  have hv := congrArg (fun n : ℕ => n.factorization q) h
  change (131*21491*sigma 1 t).factorization q = (13*61^3*t).factorization q at hv
  rw [Nat.factorization_mul (by decide) (sigma_pos 1 _ ht).ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide) ht, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hA, Nat.factorization_eq_zero_of_not_dvd hB,
    zero_add,zero_add] at hv
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht] at hv
  exact (Nat.factorization_prod_apply (fun r hr => (sigma_pos 1 _
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)).ne')).symm.trans hv

private def pairedTargets (q f : ℕ) : Prop :=
  (q = 29 ∧ (f = 5 ∨ f = 251)) ∨ (q = 251 ∧ (f = 7 ∨ f = 29))

private theorem prefix_no_square_times_order {t p u x y q f : ℕ}
    (ht : t ≠ 0) (h : ResidualBalance t) (hp : p ∈ t.primeFactors) (hp3 : 3 ≤ p)
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p}) (hpair : pairedTargets q f) :
    ¬ q^2*f ∣ t.factorization p+1 := by
  intro hl
  let D : Finset ℕ := {q, q^2, f*q, f*q^2}
  let T : Finset ℕ := {u,x,y}
  have hfacts {d : ℕ} (hd : d ∈ D) :
      1 < d ∧ Odd d ∧ ¬d ∣ 12 ∧ ¬d ∣ 60 ∧ d ∣ q^2*f ∧ q ∣ d := by
    simp only [D,mem_insert,mem_singleton] at hd
    rcases hpair with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
      rcases hd with rfl|rfl|rfl|rfl <;> decide
  have embed : D ⊆ T.image (fun r => orderOf (p : ZMod r)) := by
    intro d hd
    obtain ⟨hd1,hodd,h12,h60,hdiv,hqd⟩ := hfacts hd
    obtain ⟨r,hr,ho,hpred⟩ := residual_order_of_odd_length ht h hp hp3 hd1 hodd h12 h60 (hdiv.trans hl)
    have hqr := hqd.trans hpred
    obtain ⟨hne,hm⟩ := mem_erase.mp hr
    have hmem : r = 131 ∨ r = 21491 ∨ r = 29 ∨ r = 251 ∨ r = 5231 ∨ r = u ∨ r = x ∨ r = y := by
      simpa [hsupp,hne] using hm
    have hq : q = 29 ∨ q = 251 := hpair.elim (fun H => .inl H.1) (fun H => .inr H.1)
    apply mem_image.mpr
    refine ⟨r, ?_, ho⟩
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [T]
    all_goals rcases hq with rfl|rfl <;> norm_num at hqr
  have hfour : D.card = 4 := by
    rcases hpair with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> decide
  have hthree : T.card ≤ 3 := by
    have h1 := card_insert_le u {x,y}
    have h2 := card_insert_le x {y}
    simp only [card_singleton] at h2
    dsimp [T]
    omega
  have hh := (card_le_card embed).trans card_image_le
  omega

private theorem prefix_not_one_of_double {t p u x y q f : ℕ}
    (ht : t ≠ 0) (h : ResidualBalance t) (hp : p ∈ t.primeFactors) (hp3 : 3 ≤ p)
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p}) (hpair : pairedTargets q f)
    (hdouble : 2 ≤ (sigma 1 (p^t.factorization p)).factorization q) (hf : f ∣ t.factorization p+1) :
    p%q ≠ 1 := by
  intro h1
  have hqp : q.Prime := by rcases hpair with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have hqo : Odd q := by rcases hpair with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hcop : Nat.Coprime (q^2) f := by
    rcases hpair with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> decide
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hcon : p ≡ 1 [MOD q] := by
    change p%q = 1%q
    rw [h1, Nat.mod_eq_of_lt hqp.one_lt]
  have hlte := sigma_factorization_of_dvd_pred (a:=t.factorization p) hqp hqo hprime
    ((Nat.modEq_iff_dvd' hprime.one_le).mp hcon.symm)
  have hsq := (hqp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr (hdouble.trans hlte.le)
  exact prefix_no_square_times_order ht h hp hp3 hsupp hpair (hcop.mul_dvd_of_dvd_of_dvd hsq hf)

/-- For this literal support, two copies of each target from the same component
already rule out both residue-one exceptions and force 35 in its length. -/
theorem prefix_length_dvd_of_double_supply {t p u x y : ℕ}
    (ht : t ≠ 0) (hsq : IsSquare t) (h : ResidualBalance t) (hp : p ∈ t.primeFactors)
    (hp3 : 3 ≤ p) (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p})
    (h29 : 2 ≤ (sigma 1 (p^t.factorization p)).factorization 29)
    (h251 : 2 ≤ (sigma 1 (p^t.factorization p)).factorization 251) : 35 ∣ t.factorization p+1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have heven := Nat.isSquare_iff_even_factorization.mp hsq p hprime
  have hd29 := Nat.dvd_of_factorization_pos (Nat.ne_zero_of_lt h29)
  have hd251 := Nat.dvd_of_factorization_pos (Nat.ne_zero_of_lt h251)
  obtain ⟨h7,h5⟩ := prefix_supply_lengths hprime heven hd29 hd251
  apply prefix_length_dvd_of_supplies hprime heven hd29 hd251
  · rcases h5 with h5|h251'
    · exact prefix_not_one_of_double ht h hp hp3 hsupp (Or.inl ⟨rfl,.inl rfl⟩) h29 h5
    · exact prefix_not_one_of_double ht h hp hp3 hsupp (Or.inl ⟨rfl,.inr rfl⟩) h29 h251'
  · rcases h7 with h7|h29'
    · exact prefix_not_one_of_double ht h hp hp3 hsupp (Or.inr ⟨rfl,.inl rfl⟩) h251 h7
    · exact prefix_not_one_of_double ht h hp hp3 hsupp (Or.inr ⟨rfl,.inr rfl⟩) h251 h29'

/-- A deficit of at least two copies at each target among all the other bases
forces length divisibility by 35 at the remaining base. -/
theorem prefix_length_dvd_of_deficits {t p u x y : ℕ}
    (ht : t ≠ 0) (hsq : IsSquare t) (h : ResidualBalance t) (hp : p ∈ t.primeFactors)
    (hp3 : 3 ≤ p) (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p})
    (hgap : ∀ q ∈ ({29,251} : Finset ℕ),
      (∑ r ∈ t.primeFactors.erase p, (sigma 1 (r^t.factorization r)).factorization q) + 2 ≤
        t.factorization q) : 35 ∣ t.factorization p+1 := by
  have hw {q : ℕ} (hq : q = 29 ∨ q = 251) :
      2 ≤ (sigma 1 (p^t.factorization p)).factorization q := by
    have hsum := sum_erase_add _ (fun r => (sigma 1 (r^t.factorization r)).factorization q) hp
    rw [residual_prefix_supply_budget ht h hq] at hsum
    have hh := hgap q (by simpa using hq)
    omega
  exact prefix_length_dvd_of_double_supply ht hsq h hp hp3 hsupp (hw (.inl rfl)) (hw (.inr rfl))

private theorem prefix_half_power {p q e k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : Even e) (hn : (p : ZMod q) ≠ 1) (hg : q-1 = 2*k)
    (hd : q ∣ sigma 1 (p^e)) : (p : ZMod q)^k = 1 := by
  have hpar := Nat.even_iff.mp he
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ e+1)
  exact orderOf_dvd_iff_pow_eq_one.mp (prefix_order_bounds hp hq hn hd hg hc).1

private theorem fixed_prefix_nonsupplier {t r q : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hr : r ∈ t.primeFactors)
    (hc : r ∈ ({131,21491,29,251,5231} : Finset ℕ)) (hq : q=29 ∨ q=251) :
    ¬ q ∣ sigma 1 (r^t.factorization r) := by
  have hp := Nat.prime_of_mem_primeFactors hr
  have he := Nat.isSquare_iff_even_factorization.mp hsq r hp
  intro hd
  simp only [mem_insert,mem_singleton] at hc
  rcases hq with rfl|rfl
  · have hn : (r : ZMod 29) ≠ 1 := by rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide
    have hz := prefix_half_power (k:=14) hp (by decide) he hn (by decide) hd
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> exact (by decide : ¬ _) hz
  · have hn : (r : ZMod 251) ≠ 1 := by rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide
    have hz := prefix_half_power (k:=125) hp prime251 he hn (by decide) hd
    by_cases h5 : (r : ZMod 5) = 1
    · have hp1 : r%251 ≠ 1 := by rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide
      have hpar := Nat.even_iff.mp he
      have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ t.factorization r+1)
      have hlen := prefix_nontrivial_order (f:=5) (a:=2) (k:=3) hp prime251 (by decide)
        (by decide) hcop hp1 hd
      have hs : 5 ∣ sigma 1 (r^t.factorization r) := by
        rwa [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp (by decide), ite_eq_left h5]
      apply residual_five_not_dvd_sigma ht h
      apply hs.trans
      rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht]
      exact dvd_prod_of_mem _ hr
    · rcases hc with rfl|rfl|rfl|rfl|rfl <;>
        first | exact h5 (by decide) | exact (by decide : ¬ _) hz

/-- All valuation supply for 29 and 251 comes from the four free components. -/
theorem residual_free_prefix_budget {t p u x y q : ℕ} (ht : t ≠ 0)
    (hsq : IsSquare t) (h : ResidualBalance t)
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p}) (hq : q=29 ∨ q=251) :
    (∑ r ∈ ({u,x,y,p} : Finset ℕ), (sigma 1 (r^t.factorization r)).factorization q) =
      t.factorization q := by
  rw [← residual_prefix_supply_budget ht h hq]
  apply sum_subset
  · intro r hr
    rw [hsupp]
    simp only [mem_insert,mem_singleton] at *
    tauto
  · intro r hr hm
    apply Nat.factorization_eq_zero_of_not_dvd
    apply fixed_prefix_nonsupplier ht hsq h hr _ hq
    rw [hsupp] at hr
    simp only [mem_insert,mem_singleton] at *
    tauto

/-- It suffices to bound supply from the three free bases other than the chosen
base. The finset statement allows coincident names. -/
theorem prefix_length_dvd_of_three_deficits {t p u x y : ℕ}
    (ht : t ≠ 0) (hsq : IsSquare t) (h : ResidualBalance t) (hp3 : 3 ≤ p)
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p})
    (hgap : ∀ q ∈ ({29,251} : Finset ℕ),
      (∑ r ∈ ({u,x,y} : Finset ℕ), (sigma 1 (r^t.factorization r)).factorization q) + 2 ≤
        t.factorization q) : 35 ∣ t.factorization p+1 := by
  have hp : p ∈ t.primeFactors := by simp [hsupp]
  have hw {q : ℕ} (hq : q = 29 ∨ q = 251) :
      2 ≤ (sigma 1 (p^t.factorization p)).factorization q := by
    let F : Finset ℕ := {u,x,y,p}
    have hpF : p ∈ F := by simp [F]
    have hsub : F.erase p ⊆ {u,x,y} := by
      intro r hr
      obtain ⟨hne,hm⟩ := mem_erase.mp hr
      simpa [F,hne] using hm
    let w (r : ℕ) := (sigma 1 (r^t.factorization r)).factorization q
    have hle : ∑ r ∈ F.erase p, w r ≤ ∑ r ∈ ({u,x,y} : Finset ℕ), w r :=
      sum_le_sum_of_subset hsub
    have heq : (∑ r ∈ F.erase p, w r) + w p = t.factorization q :=
      (sum_erase_add F w hpF).trans (residual_free_prefix_budget ht hsq h hsupp hq)
    have hh := hgap q (by simpa using hq)
    change (∑ r ∈ ({u,x,y} : Finset ℕ), w r) + 2 ≤ t.factorization q at hh
    change 2 ≤ w p
    omega
  exact prefix_length_dvd_of_double_supply ht hsq h hp hp3 hsupp (hw (.inl rfl)) (hw (.inr rfl))

end OddPerfect.FiveThirds
