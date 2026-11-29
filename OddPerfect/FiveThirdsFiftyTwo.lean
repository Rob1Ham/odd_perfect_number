module

public import OddPerfect.FiveThirdsMordell
public import OddPerfect.FiveThirdsFiftyTwoPrime
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# The 61-component of exponent 52

BRANCH_MAP: A1.
Closure: At exponent 52, exclude every prime divisor of the 61-component divisor
sum as a source of any of the required primes 5, 13 and 61.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem component_divides {p v : ℕ} (hv : 0 < v) (hp : p ∈ v.primeFactors) :
    sigma 1 (p^v.factorization p) ∣ sigma 1 v := by
  rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hv.ne']
  exact dvd_prod_of_mem _ hp

private theorem fifty_two_sigma :
    sigma 1 (61^52) = 107*2333*largeLength53Factor := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61)]; decide

/-- Complete prime support of the 61-component's divisor sum. -/
theorem fifty_two_output_primes :
    (sigma 1 (61^52)).primeFactors = {107, 2333, largeLength53Factor} := by
  rw [fifty_two_sigma, Nat.primeFactors_mul (by decide) fifty_two_large_output_prime.ne_zero,
    Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 107).primeFactors,
    (by norm_num : Nat.Prime 2333).primeFactors, fifty_two_large_output_prime.primeFactors]
  ext p; simp

/-- The full product of the outputs at length 53 must divide the cofactor. -/
theorem length_fifty_three_outputs {v : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65*v)
    (he : 53 ∣ v.factorization 61 + 1) :
    107 * 2333 * largeLength53Factor ∣ v := by
  have h61 := (FiveThirdsCofactor.cofactor_shape hv h).2.2.2
  have hp : Nat.Prime 61 := by decide
  have hpart := (IndexComponent.sigma_dvd_of_length_dvd (e := 52) hp he).trans
    (component_divides hv (Nat.mem_primeFactors.mpr ⟨hp,h61,hv.ne'⟩))
  rw [fifty_two_sigma] at hpart
  exact (show Nat.Coprime _ 65 by decide).dvd_of_dvd_mul_left (h ▸ dvd_mul_of_dvd_right hpart 61)

private theorem forbidden_order {q p e t : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hc : Nat.Coprime 12 (e+1)) (hgroup : q-1 ∣ 12*t)
    (hpow : (p : ZMod q)^t ≠ 1) : ¬ q ∣ sigma 1 (p^e) := by
  let : Fact q.Prime := ⟨hq⟩
  have hne : (p : ZMod q) ≠ 1 := by intro H; simp [H] at hpow
  intro hd
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp hq, ite_eq_right hne] at hd
  have h0 : (p : ZMod q) ≠ 0 := by
    intro H; rw [H,orderOf_zero,zero_dvd_iff] at hd; omega
  have hg := (ZMod.orderOf_dvd_card_sub_one h0).trans hgroup
  exact hpow (orderOf_dvd_iff_pow_eq_one.mp ((hc.coprime_dvd_right hd).symm.dvd_of_dvd_mul_left hg))

/-- If a prime base is one of the named outputs at 61^52, its own component
cannot return 5, 13 or 61. No integral-point premise occurs here. -/
theorem length_fifty_three_nonsuppliers {v p : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61)
    (hp : p ∈ v.primeFactors)
    (hc : p = 107 ∨ p = 2333 ∨ p = largeLength53Factor) :
    (¬5 ∣ sigma 1 (p^v.factorization p)) ∧ (¬13 ∣ sigma 1 (p^v.factorization p)) ∧
      ¬61 ∣ sigma 1 (p^v.factorization p) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hr := cofactor_exponents_mod_six hv h hs hp
  have hn : ¬3 ∣ v.factorization p + 1 := by omega
  have h2 := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp
    (FiveThirdsCofactor.cofactor_shape hv h).2.1 p hprime)
  have htwo := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ v.factorization p + 1)
  have hcop : Nat.Coprime 12 (v.factorization p+1) :=
    (htwo.mul_left htwo).mul_left (Nat.prime_three.coprime_iff_not_dvd.mpr hn)
  refine ⟨forbidden_order (t := 1) (by decide) hprime hcop (by decide) ?_,
    forbidden_order (t := 1) (by decide) hprime hcop (by decide) ?_,
    forbidden_order (t := 5) (by decide) hprime hcop (by decide) ?_⟩
  all_goals rcases hc with rfl | rfl | rfl <;> decide

/-- All copies of the three required primes must come from outside both 61
and every prime factor of its divisor sum. -/
theorem fifty_two_external_supply {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61)
    (he : v.factorization 61 = 52) :
    let T := v.primeFactors.filter (fun p => p ∉ ({61,107,2333,largeLength53Factor} : Finset ℕ))
    let copies := fun q => ∑ p ∈ T, (sigma 1 (p^v.factorization p)).factorization q
    copies 5 = 1 ∧ copies 13 = 1 ∧ copies 61 = 51 := by
  dsimp only
  have sum_eq {q : ℕ} (hq : q = 5 ∨ q = 13 ∨ q = 61) :
      ∑ p ∈ v.primeFactors.filter (fun p => p ∉ ({61,107,2333,largeLength53Factor} : Finset ℕ)),
          (sigma 1 (p^v.factorization p)).factorization q = (sigma 1 v).factorization q := by
    conv_rhs => rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hv.ne']
    change _ = (∏ p ∈ v.primeFactors, sigma 1 (p ^ v.factorization p)).factorization q
    rw [Nat.factorization_prod_apply (fun p hp => (sigma_pos 1 _
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'), sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hm : p ∈ ({61,107,2333,largeLength53Factor} : Finset ℕ)
    swap
    · simp only [hm, not_false_eq_true, ite_true]
    have hc : p=61 ∨ p=107 ∨ p=2333 ∨ p=largeLength53Factor := by
      simpa only [mem_insert, mem_singleton] using hm
    have hnot : ¬q ∣ sigma 1 (p ^ v.factorization p) := by
      rcases hc with rfl | other
      · rw [he, fifty_two_sigma]
        rcases hq with rfl | rfl | rfl <;> decide
      · have ⟨n5,n13,n61⟩ := length_fifty_three_nonsuppliers hv h hs hp other
        rcases hq with rfl | rfl | rfl <;> assumption
    simp only [hm, not_true_eq_false, ite_false, Nat.factorization_eq_zero_of_not_dvd hnot]
  rw [sum_eq (Or.inl rfl), sum_eq (Or.inr (Or.inl rfl)), sum_eq (Or.inr (Or.inr rfl))]
  have val (q : ℕ) := congrArg (fun n : ℕ => n.factorization q) h
  have eqn (q : ℕ) : (61:ℕ).factorization q + (sigma 1 v).factorization q =
      (65:ℕ).factorization q + v.factorization q := by
    simpa only [Nat.factorization_mul (by decide : (61:ℕ) ≠ 0) (sigma_pos 1 v hv.ne').ne',
      Nat.factorization_mul (by decide : (65:ℕ) ≠ 0) hv.ne', Finsupp.add_apply] using val q
  have cop := (FiveThirdsCofactor.cofactor_shape hv h).2.2.1
  have zero_at {q : ℕ} (hq : q.Prime) (hd : q ∣ 2*3*5*13) :
      v.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
    (hq.coprime_iff_not_dvd.mp (cop.coprime_dvd_left hd))
  have h5 := eqn 5
  have h13 := eqn 13
  have h61 := eqn 61
  have one_at {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h1 : p^1 ∣ n) (h2 : ¬p^2 ∣ n) :
      n.factorization p = 1 := by
    rw [hp.pow_dvd_iff_le_factorization hn] at h1 h2
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 61),
    one_at (by decide : Nat.Prime 5) (by decide : (65:ℕ) ≠ 0) (by decide) (by decide),
    zero_at (by decide) (by decide)] at h5
  rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬13 ∣ 61),
    one_at (by decide : Nat.Prime 13) (by decide : (65:ℕ) ≠ 0) (by decide) (by decide),
    zero_at (by decide) (by decide)] at h13
  rw [(by decide : Nat.Prime 61).factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬61 ∣ 65),
    he] at h61
  exact ⟨by omega, by omega, by omega⟩

end OddPerfect.FiveThirds
