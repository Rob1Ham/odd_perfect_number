module

public import OddPerfect.Euler293Length253
public import OddPerfect.Euler293Supplier
import Mathlib.Tactic.NormNum.Prime

/-!
# Small primes and suppliers of the Euler component 293⁵

BRANCH_MAP: A_GT1.
Closure: At exact exponent two on 3, the presence of 53 excludes 86143 as a
supplier and limits the 53-component to one factor of 293. At exact exponent
six, 17 and supply from 86143 preclude a multiple of five as the length at 7.
-/

public section

namespace OddPerfect.Euler293

open ArithmeticFunction IndexComponent

set_option maxRecDepth 8192

private theorem joined_of_length {N p b : ℕ} (hN : N.Perfect) (hp : p.Prime)
    (hl : b+1 ∣ N.factorization p+1) : (root.extend p b).joined ∣ N :=
  joined_dvd (extend_valid (root_valid N) hN.2.ne' hp (by simpa [root] using hp.not_dvd_one) hl) hN

private theorem square_dvd {N m p : ℕ} (hN : N.Perfect) (hf : N = 293^5*m^2)
    (hm : m ≠ 0) (hp : p.Prime) (hn : p ≠ 293) (hd : p ∣ N) : p^2 ∣ N := by
  apply (hp.pow_dvd_iff_le_factorization hN.2.ne').mpr
  have := Nat.even_iff.mp (ordinary_even hf hm hp hn)
  have := (hp.dvd_iff_one_le_factorization hN.2.ne').mp hd
  omega

private theorem fourth_or_exact_two {N m p : ℕ} (hN : N.Perfect) (hf : N = 293^5*m^2)
    (hm : m ≠ 0) (hp : p.Prime) (hn : p ≠ 293) (hd : p^2 ∣ N) :
    p^4 ∣ N ∨ N.factorization p = 2 := by
  have := Nat.even_iff.mp (ordinary_even hf hm hp hn)
  have := (hp.pow_dvd_iff_le_factorization hN.2.ne').mp hd
  rw [hp.pow_dvd_iff_le_factorization hN.2.ne']
  omega

private theorem fixed_fourths {N m : ℕ} (hN : N.Perfect) (hf : N = 293^5*m^2)
    (hq : ¬ 293 ∣ m) (h3 : N.factorization 3 = 2) :
    7^4 ∣ N ∧ 13^4 ∣ N ∧ 19^4 ∣ N ∧ 79^4 ∣ N ∧ 86143^4 ∣ N := by
  have hm : m ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  let s := root.extend 293 5
  have hv : Valid s N := euler_state_valid hN hf hq
  have hj := joined_dvd hv hN
  have hj3 := joined_of_length (p := 3) (b := 2) hN Nat.prime_three (by rw [h3])
  have lift (p : ℕ) (hp : p.Prime) (hn : p ≠ 293) (hd : p ∣ N)
      (hnew : ¬ p ∣ s.component) (ht : 3^3 ∣ (s.extend p 2).joined) : p^4 ∣ N := by
    rcases fourth_or_exact_two hN hf hm hp hn (square_dvd hN hf hm hp hn hd) with h4 | he
    · exact h4
    · have hh := joined_dvd (extend_valid hv hN.2.ne' hp hnew (by rw [he] : 2+1 ∣ N.factorization p+1)) hN
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hN.2.ne').mp (ht.trans hh)
      omega
  refine ⟨lift 7 (by decide) (by decide) ((by decide : 7 ∣ s.joined).trans hj) (by decide) (by decide),
    lift 13 (by decide) (by decide) ((by decide : 13 ∣ (root.extend 3 2).joined).trans hj3) (by decide) (by decide),
    lift 19 (by decide) (by decide) ((by decide : 19 ∣ s.joined).trans hj) (by decide) (by decide),
    lift 79 (by decide) (by decide) ((by decide : 79 ∣ s.joined).trans hj) (by decide) (by decide),
    lift 86143 (by norm_num) (by decide) ((by decide : 86143 ∣ s.joined).trans hj) (by decide) (by decide)⟩

private theorem six_of_four_ne_four {n : ℕ} (he : n % 2 = 0) (h4 : 4 ≤ n) (hn : n ≠ 4) :
    6 ≤ n := by omega

/-- If 53 is present at exact 3², the forced prime 86143 cannot supply any
copy of 293, even when other prime powers share supply. -/
theorem no_large_supplier_of_fifty_three {N m : ℕ} (hN : N.Perfect)
    (hf : N = 293^5*m^2) (hq : ¬293 ∣ m) (h3 : N.factorization 3 = 2) (h53 : 53 ∣ N) :
    ¬ 293 ∣ sigma 1 (86143 ^ N.factorization 86143) := by
  intro hs
  have hm : m ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  obtain ⟨h7,h13,h19,h79,h86⟩ := fixed_fourths hN hf hq h3
  obtain ⟨h587,h3517⟩ := large_supplier_forces_two_primes hN hs
  have h587' := square_dvd hN hf hm (by norm_num : Nat.Prime 587) (by decide) h587
  have h3517' := square_dvd hN hf hm (by norm_num : Nat.Prime 3517) (by decide) h3517
  have h53' := square_dvd hN hf hm (by decide : Nat.Prime 53) (by decide) h53
  have hq5 : 293^5 ∣ N := hf ▸ dvd_mul_right ..
  have h32 := (Nat.prime_three.pow_dvd_iff_le_factorization hN.2.ne').mpr h3.ge
  have h2 := Nat.even_iff.mp (ordinary_even hf hm (by decide : Nat.Prime 7) (by decide))
  have h4 := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hN.2.ne').mp h7
  by_cases h : N.factorization 7 = 4
  · have hj := joined_of_length (p := 7) (b := 4) hN (by decide : Nat.Prime 7) (by rw [h])
    have h28 := (by decide : 2801^1 ∣ (root.extend 7 4).joined).trans hj
    apply exclude_abundant_powers hN [(293,5),(3,2),(7,4),(13,4),(19,4),(79,4),(86143,4),(53,2),(587,2),(3517,2),(2801,1)]
      (by simp only [List.forall_mem_cons]; repeat' constructor <;> norm_num)
      (by decide +kernel) (by decide +kernel)
    simp only [List.forall_mem_cons]
    exact ⟨hq5,h32,h7,h13,h19,h79,h86,h53',h587',h3517',h28,by simp⟩
  · have h76 := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hN.2.ne').mpr (six_of_four_ne_four h2 h4 h)
    apply exclude_abundant_powers hN [(293,5),(3,2),(7,6),(13,4),(19,4),(79,4),(86143,4),(53,2),(587,2),(3517,2)]
      (by simp only [List.forall_mem_cons]; repeat' constructor <;> norm_num)
      (by decide +kernel) (by decide +kernel)
    simp only [List.forall_mem_cons]
    exact ⟨hq5,h32,h76,h13,h19,h79,h86,h53',h587',h3517',by simp⟩

/-- A multiple of 293 at the 53-component forces both 587 and 1759. Their
combined abundancy excludes every such length at exact exponent two on 3. -/
theorem no_fifty_three_length_multiple_of_293 {N m : ℕ} (hN : N.Perfect)
    (hf : N = 293^5*m^2) (hq : ¬293 ∣ m) (h3 : N.factorization 3 = 2) :
    ¬293 ∣ N.factorization 53 + 1 := by
  intro hl
  have hm : m ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  obtain ⟨h7,h13,h19,h79,h86⟩ := fixed_fourths hN hf hq h3
  have hj := joined_of_length (p := 53) (b := 292) hN (by decide) hl
  have h587 := square_dvd hN hf hm (by norm_num : Nat.Prime 587) (by decide)
    ((by decide +kernel : 587 ∣ (root.extend 53 292).joined).trans hj)
  have h1759 := square_dvd hN hf hm (by norm_num : Nat.Prime 1759) (by decide)
    ((by decide +kernel : 1759 ∣ (root.extend 53 292).joined).trans hj)
  have h53 := (by decide +kernel : 53^4 ∣ (root.extend 53 292).joined).trans hj
  have hq5 : 293^5 ∣ N := hf ▸ dvd_mul_right ..
  have h32 := (Nat.prime_three.pow_dvd_iff_le_factorization hN.2.ne').mpr h3.ge
  apply exclude_abundant_powers hN [(293,5),(3,2),(7,4),(13,4),(19,4),(79,4),(86143,4),(53,4),(587,2),(1759,2)]
    (by simp only [List.forall_mem_cons]; repeat' constructor <;> norm_num)
    (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨hq5,h32,h7,h13,h19,h79,h86,h53,h587,h1759,by simp⟩

/-- The 53-component can contribute at most one of the five required copies
of 293, including when its length is any multiple of 73. -/
theorem no_double_supply_from_fifty_three {N m : ℕ} (hN : N.Perfect)
    (hf : N = 293^5*m^2) (hq : ¬293 ∣ m) (h3 : N.factorization 3 = 2) :
    ¬293^2 ∣ sigma 1 (53 ^ N.factorization 53) := by
  intro h
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 53)] at h
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hcast
  have hpow := geom_sum_mul (53 : ZMod (293^2)) (N.factorization 53 + 1)
  rw [hcast, zero_mul, eq_comm, sub_eq_zero] at hpow
  let : Fact (Nat.Prime 293) := ⟨by decide⟩
  have hord : orderOf ((53 : ZMod (293^2))^73) = 293 := orderOf_eq_prime (by decide) (by decide)
  apply no_fifty_three_length_multiple_of_293 hN hf hq h3
  rw [← hord]
  apply orderOf_dvd_of_pow_eq_one
  rw [← pow_mul, Nat.mul_comm, pow_mul, hpow, one_pow]

/-- If 53 occurs at exact 3², the ordinary components outside 53 and 86143
must jointly supply at least four copies of 293. -/
theorem outside_293_supply_at_least_four {N m : ℕ} (hN : N.Perfect)
    (hf : N = 293^5*m^2) (hq : ¬293 ∣ m) (h3 : N.factorization 3 = 2) (h53 : 53 ∣ N) :
    4 ≤ ∑ p ∈ (N.primeFactors.erase 53).erase 86143,
      (sigma 1 (p ^ N.factorization p)).factorization 293 := by
  have hm : m ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  have hp : Nat.Prime 293 := by decide
  have hex : N.factorization 293 = 5 := by
    rw [hf, Nat.factorization_mul (by decide) (pow_ne_zero _ hm), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hq (hp.dvd_of_dvd_pow h)),
      Nat.add_zero, Nat.factorization_pow_self hp]
  have hval := factorization_eq_sum_sigma_factorizations hN (by decide : Odd 293) hp
  have hj := joined_dvd (euler_state_valid hN hf hq) hN
  have h53m : 53 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h53,hN.2.ne'⟩
  have h86m : 86143 ∈ N.primeFactors.erase 53 := Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by norm_num, (by decide : 86143 ∣ (root.extend 293 5).joined).trans hj,hN.2.ne'⟩⟩
  have h86 := Nat.factorization_eq_zero_of_not_dvd (no_large_supplier_of_fifty_three hN hf hq h3 h53)
  have h53lo := no_double_supply_from_fifty_three hN hf hq h3
  rw [hp.pow_dvd_iff_le_factorization (sigma_pos 1 _ (pow_ne_zero _ (by decide : (53:ℕ) ≠ 0))).ne'] at h53lo
  let f := fun p : ℕ => (sigma 1 (p ^ N.factorization p)).factorization 293
  have hs := Finset.sum_erase_add _ f h53m
  have ht := Finset.sum_erase_add _ f h86m
  change f 86143 = 0 at h86
  change ¬2 ≤ f 53 at h53lo
  change N.factorization 293 = ∑ p ∈ N.primeFactors, f p at hval
  change 4 ≤ ∑ p ∈ (N.primeFactors.erase 53).erase 86143, f p
  omega

/-- At exact 3⁶, if 17 occurs and 86143 supplies any 293, then the length
at 7 cannot be any multiple of five. The exponents at 17 and 19 are free. -/
theorem no_five_at_seven_of_seventeen_and_large_supplier {N m : ℕ} (hN : N.Perfect)
    (hf : N = 293^5*m^2) (hq : ¬293 ∣ m) (h3 : N.factorization 3 = 6) (h17 : 17 ∣ N)
    (hs : 293 ∣ sigma 1 (86143 ^ N.factorization 86143)) : ¬5 ∣ N.factorization 7+1 := by
  intro hl
  have hm : m ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  let s := root.extend 293 5
  have hj : s.joined ∣ N := joined_dvd (euler_state_valid hN hf hq) hN
  have h7j := joined_of_length (p := 7) (b := 4) hN (by decide) hl
  have h3j := joined_of_length (p := 3) (b := 6) hN Nat.prime_three (by rw [h3])
  have h36 := (Nat.prime_three.pow_dvd_iff_le_factorization hN.2.ne').mpr h3.ge
  have hq5 : 293^5 ∣ N := hf ▸ dvd_mul_right ..
  have h74 := (by decide : 7^4 ∣ (root.extend 7 4).joined).trans h7j
  have h2801 := (by decide : 2801^1 ∣ (root.extend 7 4).joined).trans h7j
  have h192 := (by decide : 19^2 ∣ s.joined).trans hj
  have h792 := square_dvd hN hf hm (by decide : Nat.Prime 79) (by decide)
    ((by decide : 79 ∣ s.joined).trans hj)
  have h862 := square_dvd hN hf hm (by norm_num : Nat.Prime 86143) (by decide)
    ((by decide : 86143 ∣ s.joined).trans hj)
  have h1093 := square_dvd hN hf hm (by norm_num : Nat.Prime 1093) (by decide)
    ((by decide : 1093 ∣ (root.extend 3 6).joined).trans h3j)
  have h172 := square_dvd hN hf hm (by decide : Nat.Prime 17) (by decide) h17
  obtain ⟨h587,h3517⟩ := large_supplier_forces_two_primes hN hs
  have h587' := square_dvd hN hf hm (by norm_num : Nat.Prime 587) (by decide) h587
  have h3517' := square_dvd hN hf hm (by norm_num : Nat.Prime 3517) (by decide) h3517
  have exceeds (p : ℕ) (hp : p.Prime) (hd : p^1 ∣ N)
      (hne : [(293,5),(3,6),(7,4),(19,2),(79,2),(86143,2),(1093,2),(17,2),(587,2),(3517,2),(2801,1),(p,1)].Pairwise
        (fun z w : ℕ × ℕ => z.1 ≠ w.1))
      (high : 2*listValue [(293,5),(3,6),(7,4),(19,2),(79,2),(86143,2),(1093,2),(17,2),(587,2),(3517,2),(2801,1),(p,1)] <
        listFormalSigma [(293,5),(3,6),(7,4),(19,2),(79,2),(86143,2),(1093,2),(17,2),(587,2),(3517,2),(2801,1),(p,1)]) : False := by
    apply exclude_abundant_powers hN _ (by simp only [List.forall_mem_cons, hp, true_and]; repeat' constructor <;> norm_num) hne high
    simp only [List.forall_mem_cons]
    exact ⟨hq5,h36,h74,h192,h792,h862,h1093,h172,h587',h3517',h2801,hd,by simp⟩
  obtain h194 | he19 := fourth_or_exact_two hN hf hm (by decide : Nat.Prime 19) (by decide) h192
  · obtain h174 | he17 := fourth_or_exact_two hN hf hm (by decide : Nat.Prime 17) (by decide) h172
    · apply exclude_abundant_powers hN [(293,5),(3,6),(7,4),(19,4),(79,2),(86143,2),(1093,2),(17,4),(587,2),(3517,2),(2801,1)]
        (by simp only [List.forall_mem_cons]; repeat' constructor <;> norm_num)
        (by decide +kernel) (by decide +kernel)
      simp only [List.forall_mem_cons]
      exact ⟨hq5,h36,h74,h194,h792,h862,h1093,h174,h587',h3517',h2801,by simp⟩
    · have hj17 := joined_of_length (p := 17) (b := 2) hN (by decide) (by rw [he17])
      exact exceeds 307 (by decide) ((by decide : 307^1 ∣ (root.extend 17 2).joined).trans hj17)
        (by decide +kernel) (by decide +kernel)
  · have hj19 := joined_of_length (p := 19) (b := 2) hN (by decide) (by rw [he19])
    exact exceeds 127 (by decide) ((by decide : 127^1 ∣ (root.extend 19 2).joined).trans hj19)
      (by decide +kernel) (by decide +kernel)

/-- For any exponent at least four on 3, the presence of 17 prevents the
length at 7 from being divisible by seven, since that length forces 29. -/
theorem no_seven_at_seven_of_seventeen {N m : ℕ} (hN : N.Perfect)
    (hf : N = 293^5*m^2) (hq : ¬293 ∣ m) (h3 : 4 ≤ N.factorization 3) (h17 : 17 ∣ N) :
    ¬7 ∣ N.factorization 7+1 := by
  intro hl
  have hm : m ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  have h172 := square_dvd hN hf hm (by decide : Nat.Prime 17) (by decide) h17
  have h34 := (Nat.prime_three.pow_dvd_iff_le_factorization hN.2.ne').mpr h3
  have hj := joined_dvd (euler_state_valid hN hf hq) hN
  have h192 := (by decide : 19^2 ∣ (root.extend 293 5).joined).trans hj
  have hj7 := joined_of_length (p := 7) (b := 6) hN (by decide) hl
  have h76 := (by decide : 7^6 ∣ (root.extend 7 6).joined).trans hj7
  have h29 := (by decide : 29^1 ∣ (root.extend 7 6).joined).trans hj7
  apply exclude_abundant_powers hN [(3,4),(7,6),(19,2),(17,2),(29,1)]
    (by simp only [List.forall_mem_cons]; repeat' constructor <;> norm_num)
    (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨h34,h76,h192,h172,h29,by simp⟩

end OddPerfect.Euler293
