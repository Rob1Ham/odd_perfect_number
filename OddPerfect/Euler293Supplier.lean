module

public import OddPerfect.Reciprocity
import OddPerfect.Valuations
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Euler component 293⁵

BRANCH_MAP: A_GT1

Closure: Excludes candidates in which 86143 supplies 293 and either 587 or 3517 is missing.

Closure: Excludes every candidate with Euler component 293⁵ whose ordinary prime-power lengths are all coprime to 73 × 293.
-/

public section

namespace OddPerfect.Euler293

open ArithmeticFunction Finset

/-- At a supplier of 293 the length is divisible by 293 in residue 1,
and the base has order 73 at every other supplying residue. -/
private theorem supplier_length {p e : ℕ} (hp : p.Prime) (he : Even e)
    (hsupply : 293 ∣ sigma 1 (p ^ e)) :
    ((p : ZMod 293) = 1 ∧ 293 ∣ e + 1) ∨
    (orderOf (p : ZMod 293) = 73 ∧ 73 ∣ e + 1) := by
  have hq : Nat.Prime 293 := by norm_num
  let : Fact (Nat.Prime 293) := ⟨hq⟩
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp hq] at hsupply
  by_cases hone : (p : ZMod 293) = 1
  · exact Or.inl ⟨hone, by simpa [hone] using hsupply⟩
  · simp only [hone, ite_false] at hsupply
    have hp0 : (p : ZMod 293) ≠ 0 := by
      intro hz
      rw [hz, orderOf_zero, zero_dvd_iff] at hsupply
      omega
    have hodd : Odd (e + 1) := Nat.odd_iff.mpr (by have := Nat.even_iff.mp he; omega)
    have hcop := (Nat.coprime_two_right.mpr (hodd.of_dvd_nat hsupply)).pow_right 2
    have hdiv : orderOf (p : ZMod 293) ∣ 4 * 73 := ZMod.orderOf_dvd_card_sub_one hp0
    have hord : orderOf (p : ZMod 293) = 73 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 73)).mp (hcop.dvd_of_dvd_mul_left hdiv)).resolve_left
        (fun h => hone (orderOf_eq_one_iff.mp h))
    exact Or.inr ⟨hord, hord ▸ hsupply⟩

/-- Any odd perfect candidate with the indicated Euler component has an ordinary
prime supplier of exponent at least 72, with 73 or 293 dividing its length. -/
theorem ordinary_supplier {N m : ℕ} (hN : N.Perfect) (ho : Odd N)
    (hform : N = 293 ^ 5 * m ^ 2) (hcop : ¬ 293 ∣ m) :
    ∃ p ∈ N.primeFactors.erase 293,
      293 ∣ sigma 1 (p ^ N.factorization p) ∧ 72 ≤ N.factorization p ∧
      (((p : ZMod 293) = 1 ∧ 293 ∣ N.factorization p + 1) ∨
       (orderOf (p : ZMod 293) = 73 ∧ 73 ∣ N.factorization p + 1)) := by
  have hq : Nat.Prime 293 := by norm_num
  have hm : m ≠ 0 := by intro h; exact hcop (h ▸ dvd_zero _)
  have hfac : N.factorization 293 = 5 := by
    rw [hform, Nat.factorization_mul (by decide) (pow_ne_zero _ hm),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (fun h => hcop (hq.dvd_of_dvd_pow h)),
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.factorization_self]
  have hmem : 293 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, (hq.dvd_iff_one_le_factorization hN.2.ne').mpr (by omega), hN.2.ne'⟩
  obtain ⟨p, hp, _, _, _, hedge, _⟩ :=
    euler_five_mod_eight_two_character_classes hN ho hmem (by decide) (hfac ▸ (by decide : Odd 5))
  have hpprime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hne : ¬ p ∣ 293 ^ 5 := fun h => (Finset.mem_erase.mp hp).1
    ((Nat.prime_dvd_prime_iff_eq hpprime hq).mp (hpprime.dvd_of_dvd_pow h))
  have he : Even (N.factorization p) := by
    rw [hform, Nat.factorization_mul (by decide) (pow_ne_zero _ hm), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hne, zero_add, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
    exact even_two_mul _
  have hlength := supplier_length hpprime he hedge.2.2
  refine ⟨p, hp, hedge.2.2, ?_, hlength⟩
  rcases hlength with ⟨_, h⟩ | ⟨_, h⟩
  · have := Nat.le_of_dvd (Nat.succ_pos _) h
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos _) h
    omega

/-- Eliminates every candidate in which all ordinary component lengths
avoid both 73 and 293, with no upper bound on those lengths. -/
theorem no_candidate_of_avoiding_lengths {N m : ℕ} (hN : N.Perfect) (ho : Odd N)
    (hform : N = 293 ^ 5 * m ^ 2) (hcop : ¬ 293 ∣ m)
    (havoid : ∀ p ∈ N.primeFactors.erase 293,
      (¬ 73 ∣ N.factorization p + 1) ∧ (¬ 293 ∣ N.factorization p + 1)) : False := by
  obtain ⟨p, hp, _, _, hlen⟩ := ordinary_supplier hN ho hform hcop
  rcases hlen with ⟨_, h293⟩ | ⟨_, h73⟩
  · exact (havoid p hp).2 h293
  · exact (havoid p hp).1 h73

/-- Primality of the index and two modular power calculations certify exact
order 293 in both output fields. -/
theorem large_supplier_output_orders :
    orderOf (86143 : ZMod 587) = 293 ∧ orderOf (86143 : ZMod 3517) = 293 := by
  have h293 : Nat.Prime 293 := by norm_num
  have cert {r : ℕ} (hne : (86143 : ZMod r) ≠ 1) (hpow : (86143 : ZMod r)^293 = 1) :
      orderOf (86143 : ZMod r) = 293 :=
    ((Nat.dvd_prime h293).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (fun ho => hne (orderOf_eq_one_iff.mp ho))
  exact ⟨cert (by decide) (by decide), cert (by decide) (by decide)⟩

/-- If 86143 supplies even one copy of 293, both explicit output primes
occur in the perfect number, including when the supply of 293 is shared. -/
theorem large_supplier_forces_two_primes {N : ℕ} (hN : N.Perfect)
    (hs : 293 ∣ sigma 1 (86143 ^ N.factorization 86143)) : 587 ∣ N ∧ 3517 ∣ N := by
  have hp : Nat.Prime 86143 := by norm_num
  have h293 : Nat.Prime 293 := by norm_num
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp h293,
    ite_eq_left (by decide : ((86143 : ℕ) : ZMod 293) = 1)] at hs
  have forced {r : ℕ} (hr : r.Prime) (ho : Odd r) (hne : (86143 : ZMod r) ≠ 1)
      (hord : orderOf (86143 : ZMod r) = 293) : r ∣ N := by
    apply dvd_perfect_of_order_test hN hp hr ho
      ((hp.pow_dvd_iff_le_factorization hN.2.ne').mpr (le_refl _))
      (fun h => (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization hN.2.ne').mp h))
    simpa only [Nat.cast_ofNat, hne, ↓reduceIte, hord] using hs
  exact ⟨forced (by norm_num) (by decide) (by decide) large_supplier_output_orders.1,
    forced (by norm_num) (by decide) (by decide) large_supplier_output_orders.2⟩

/-- A missing output contradicts supply at the exact exponent of 86143. -/
theorem no_candidate_of_missing_large_supplier_output {N : ℕ} (hN : N.Perfect)
    (hs : 293 ∣ sigma 1 (86143 ^ N.factorization 86143)) (hmiss : ¬587 ∣ N ∨ ¬3517 ∣ N) :
    False := by
  have hout := large_supplier_forces_two_primes hN hs
  exact hmiss.elim (fun h => h hout.1) (fun h => h hout.2)

private instance prime86143Fact : Fact (Nat.Prime 86143) := ⟨by norm_num⟩

/-- At every even exponent the output prime 587 cannot return a factor
to 86143, since its order does not divide half the field group order. -/
theorem no_return_from_587 {e : ℕ} (he : Even e) : ¬86143 ∣ sigma 1 (587 ^ e) := by
  have hp : Nat.Prime 86143 := by norm_num
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff (by norm_num : Nat.Prime 587) hp,
    ite_eq_right (by decide : ((587 : ℕ) : ZMod 86143) ≠ 1)]
  intro h
  have hd : orderOf (587 : ZMod 86143) ∣ 2 * 43071 :=
    ZMod.orderOf_dvd_card_sub_one (by decide : (587 : ZMod 86143) ≠ 0)
  have heo : Odd (e + 1) := Nat.odd_iff.mpr (by have := Nat.even_iff.mp he; omega)
  have hhalf := (heo.of_dvd_nat h).coprime_two_right.dvd_of_dvd_mul_left hd
  exact (by decide : (587 : ZMod 86143)^43071 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp hhalf)

/-- In the family 293⁵m², 587 cannot return a factor for any m. -/
theorem no_return_from_587_in_candidate (m : ℕ) :
    ¬86143 ∣ sigma 1 (587 ^ (293 ^ 5 * m ^ 2).factorization 587) := by
  apply no_return_from_587
  by_cases hm : m = 0
  · simp [hm]
  rw [Nat.factorization_mul (by decide) (pow_ne_zero _ hm), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬587 ∣ 293 ^ 5), zero_add,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact even_two_mul _

private theorem three_dvd_length_of_return_from_3517 {e : ℕ} (h : 86143 ∣ sigma 1 (3517 ^ e)) :
    3 ∣ e + 1 := by
  have hp : Nat.Prime 86143 := by norm_num
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff (by norm_num : Nat.Prime 3517) hp,
    ite_eq_right (by decide : ((3517 : ℕ) : ZMod 86143) ≠ 1)] at h
  have hd : orderOf (3517 : ZMod 86143) ∣ 3 * 28714 :=
    ZMod.orderOf_dvd_card_sub_one (by decide : (3517 : ZMod 86143) ≠ 0)
  by_contra hnot
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h3 => hnot (h3.trans h))).symm
  exact (by decide : (3517 : ZMod 86143)^28714 ≠ 1)
    (orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left hd))

/-- At exponent two on 3, the Euler component uses all of its incoming
valuation. A return from 3517 would supply a third factor of 3. -/
theorem no_return_from_3517_at_three_squared {N : ℕ} (hN : N.Perfect)
    (h293 : N.factorization 293 = 5) (h3 : N.factorization 3 = 2) :
    ¬86143 ∣ sigma 1 (3517 ^ N.factorization 3517) := by
  intro hs
  have hp293 : Nat.Prime 293 := by norm_num
  have hp3517 : Nat.Prime 3517 := by norm_num
  have hlen := three_dvd_length_of_return_from_3517 hs
  have h293mem : 293 ∈ N.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp293, (hp293.dvd_iff_one_le_factorization hN.2.ne').mpr (by omega), hN.2.ne'⟩
  have h3517mem : 3517 ∈ N.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp3517, (hp3517.dvd_iff_one_le_factorization hN.2.ne').mpr (by omega), hN.2.ne'⟩
  let f := fun p : ℕ => (sigma 1 (p ^ N.factorization p)).factorization 3
  have ht : 2 ≤ f 293 := by
    dsimp [f]
    rw [h293]
    apply (Nat.prime_three.pow_dvd_iff_le_factorization (sigma_pos 1 _ (by decide)).ne').mp
    rw [sigma_one_apply_prime_pow hp293]
    decide
  have hu : 1 ≤ f 3517 := by
    apply (Nat.prime_three.dvd_iff_one_le_factorization
      (sigma_pos 1 _ (pow_ne_zero _ hp3517.ne_zero)).ne').mp
    rwa [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp3517 Nat.prime_three,
      ite_eq_left (by decide : ((3517 : ℕ) : ZMod 3) = 1)]
  have hsum : f 293 + f 3517 ≤ N.factorization 3 := calc
    _ = ∑ p ∈ ({293, 3517} : Finset ℕ), f p := (sum_pair (by decide : (293 : ℕ) ≠ 3517)).symm
    _ ≤ ∑ p ∈ N.primeFactors, f p := sum_le_sum_of_subset (by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact h293mem
      · exact h3517mem)
    _ = N.factorization 3 := (factorization_eq_sum_sigma_factorizations hN (by decide) Nat.prime_three).symm
  omega

end OddPerfect.Euler293
