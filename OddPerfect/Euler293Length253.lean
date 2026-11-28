module

public import OddPerfect.IndexState
public import OddPerfect.QuasiFactors
import OddPerfect.FourthPowerSpoof
import Mathlib.Tactic.NormNum.Prime

/-!
# A forced abundant divisor at the Euler component 293⁵

BRANCH_MAP: A_GT1

Closure: Excludes every candidate with Euler component 293⁵ for which 253 divides the exponent of 3 plus one.
-/

public section

namespace OddPerfect.Euler293
open ArithmeticFunction IndexComponent

private theorem coprime_powers_dvd {l : List (ℕ × ℕ)} {N : ℕ}
    (hc : l.Pairwise (fun z w => z.1 ≠ w.1))
    (hp : ∀ z ∈ l, z.1.Prime) (hd : ∀ z ∈ l, z.1 ^ z.2 ∣ N) :
    listValue l ∣ N := by
  induction l with
  | nil => simp [listValue]
  | cons z zs ih =>
    obtain ⟨hne, htail⟩ := List.pairwise_cons.mp hc
    have hz := hp z (.head _)
    have hcop : z.1.Coprime (listValue zs) := by
      apply hz.coprime_iff_not_dvd.mpr
      intro h
      obtain ⟨w, hw, hw'⟩ := prime_dvd_value hz zs h
      exact hne w hw ((Nat.prime_dvd_prime_iff_eq hz (hp w (.tail _ hw))).mp hw')
    exact (hcop.pow_left _).mul_dvd_of_dvd_of_dvd (hd z (.head _))
      (ih htail (fun w hw => hp w (.tail _ hw)) (fun w hw => hd w (.tail _ hw)))

theorem exclude_abundant_powers {N : ℕ} (hN : N.Perfect) (l : List (ℕ × ℕ))
    (hp : ∀ z ∈ l, z.1.Prime) (hc : l.Pairwise (fun z w => z.1 ≠ w.1))
    (ha : 2 * listValue l < listFormalSigma l) (hd : ∀ z ∈ l, z.1 ^ z.2 ∣ N) : False := by
  rw [listFormalSigma_eq_of_distinct_primes hp hc] at ha
  have hab : (listValue l).Abundant := by
    rwa [Nat.abundant_iff_sum_divisors, ← sigma_one_apply]
  exact ((Nat.perfect_iff_not_abundant_and_not_deficient hN.2.ne).mp hN).1
    (hab.of_dvd (coprime_powers_dvd hc hp hd) hN.2.ne')

set_option maxRecDepth 8192 in
private theorem length253_abundance {N : ℕ} (hN : N.Perfect) (h293 : 293^5 ∣ N)
    (h3 : 3^16 ∣ N) (h7 : 7^2 ∣ N) (h19 : 19^2 ∣ N) (h79 : 79^2 ∣ N)
    (h86143 : 86143^2 ∣ N) (h23 : 23^2 ∣ N) (h47 : 47^2 ∣ N) (h3851 : 3851^2 ∣ N) :
    (¬ 7^4 ∣ N) ∧ (¬ 37 ∣ N) ∧ (19^4 ∣ N → 23^4 ∣ N → 47^4 ∣ N → False) := by
  refine ⟨fun h7' => ?_, fun h37 => ?_, fun h19' h23' h47' => ?_⟩
  · apply exclude_abundant_powers hN
      [(293,5),(3,16),(7,4),(19,2),(79,2),(86143,2),(23,2),(47,2),(3851,2)]
      (by simp only [List.forall_mem_cons]; repeat' constructor <;> norm_num)
      (by decide +kernel) (by decide +kernel)
    simp only [List.forall_mem_cons]
    exact ⟨h293,h3,h7',h19,h79,h86143,h23,h47,h3851,by simp⟩
  · apply exclude_abundant_powers hN
      [(293,5),(3,16),(7,2),(19,2),(79,2),(86143,2),(23,2),(47,2),(3851,2),(37,1)]
      (by simp only [List.forall_mem_cons]; repeat' constructor <;> norm_num)
      (by decide +kernel) (by decide +kernel)
    simp only [List.forall_mem_cons]
    exact ⟨h293,h3,h7,h19,h79,h86143,h23,h47,h3851,by simpa using h37,by simp⟩
  · apply exclude_abundant_powers hN
      [(293,5),(3,16),(7,2),(19,4),(79,2),(86143,2),(23,4),(47,4),(3851,2)]
      (by simp only [List.forall_mem_cons]; repeat' constructor <;> norm_num)
      (by decide +kernel) (by decide +kernel)
    simp only [List.forall_mem_cons]
    exact ⟨h293,h3,h7,h19',h79,h86143,h23',h47',h3851,by simp⟩

theorem ordinary_even {N m p : ℕ} (hform : N = 293^5*m^2) (hm : m ≠ 0)
    (hp : p.Prime) (hdiff : p ≠ 293) : Even (N.factorization p) := by
  have hnot : ¬ p ∣ 293^5 := fun h => hdiff
    ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 293)).mp (hp.dvd_of_dvd_pow h))
  rw [hform, Nat.factorization_mul (by decide) (pow_ne_zero _ hm), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot, zero_add, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul]
  exact even_two_mul _

theorem euler_state_valid {N m : ℕ} (hN : N.Perfect) (hform : N = 293^5*m^2)
    (hcop : ¬ 293 ∣ m) : Valid (root.extend 293 5) N := by
  have hq : Nat.Prime 293 := by norm_num
  have hm : m ≠ 0 := by intro h; exact hcop (h ▸ dvd_zero _)
  have hqexp : N.factorization 293 = 5 := by
    rw [hform, Nat.factorization_mul (by decide) (pow_ne_zero _ hm),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (fun h => hcop (hq.dvd_of_dvd_pow h)),
      Nat.factorization_pow_self hq]
  exact extend_valid (root_valid N) hN.2.ne' hq (by decide) (by rw [hqexp])

private theorem two_of_positive_even {k : ℕ} (he : k % 2 = 0) (hl : 1 ≤ k) : 2 ≤ k := by
  omega

private theorem two_or_four {k : ℕ} (he : k % 2 = 0) (hl : 2 ≤ k) : k = 2 ∨ 4 ≤ k := by
  omega

private theorem four_of_three {k : ℕ} (he : k % 2 = 0) (hl : 3 ≤ k) : 4 ≤ k := by
  omega

/-- The length assumption alone contradicts perfection, with arbitrary
exponents and arbitrarily many other ordinary prime factors. -/
theorem no_length253 {N m : ℕ} (hN : N.Perfect) (hform : N = 293^5*m^2) (hcop : ¬ 293 ∣ m)
    (hlen : 253 ∣ N.factorization 3 + 1) : False := by
  have hm : m ≠ 0 := by intro h; exact hcop (h ▸ dvd_zero _)
  let qState := root.extend 293 5
  have hqstate : Valid qState N := euler_state_valid hN hform hcop
  have hqjoined := joined_dvd hqstate hN
  let state11 := root.extend 3 10
  let state23 := root.extend 3 22
  have hj11 : state11.joined ∣ N := joined_dvd
    (extend_valid (root_valid N) hN.2.ne' (by decide : Nat.Prime 3) (by decide)
      ((by decide : 10+1 ∣ 253).trans hlen)) hN
  have hj23 : state23.joined ∣ N := joined_dvd
    (extend_valid (root_valid N) hN.2.ne' (by decide : Nat.Prime 3) (by decide)
      ((by decide : 22+1 ∣ 253).trans hlen)) hN
  have h2 (p : ℕ) (hp : p.Prime) (hdiff : p ≠ 293) (hd : p ∣ N) : p^2 ∣ N := by
    have he := Nat.even_iff.mp (ordinary_even hform hm hp hdiff)
    have hlow := (hp.dvd_iff_one_le_factorization hN.2.ne').mp hd
    exact (hp.pow_dvd_iff_le_factorization hN.2.ne').mpr (two_of_positive_even he hlow)
  have h7 := h2 7 (by decide) (by decide) ((by decide +kernel : 7 ∣ qState.joined).trans hqjoined)
  have h19 := h2 19 (by decide) (by decide) ((by decide +kernel : 19 ∣ qState.joined).trans hqjoined)
  have h79 := h2 79 (by decide) (by decide) ((by decide +kernel : 79 ∣ qState.joined).trans hqjoined)
  have h86 := h2 86143 (by norm_num) (by decide) ((by decide +kernel : 86143 ∣ qState.joined).trans hqjoined)
  have h23 := h2 23 (by decide) (by decide) ((by decide +kernel : 23 ∣ state11.joined).trans hj11)
  have h47 := h2 47 (by decide) (by decide) ((by decide +kernel : 47 ∣ state23.joined).trans hj23)
  have h38 := h2 3851 (by norm_num) (by decide) ((by decide +kernel : 3851 ∣ state11.joined).trans hj11)
  have hq5 : 293^5 ∣ N := by rw [hform]; exact dvd_mul_right _ _
  have he3 := Nat.le_of_dvd (Nat.succ_pos _) hlen
  have h316 : 3^16 ∣ N := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hN.2.ne').mpr
    ((by decide : 16 ≤ 252).trans (Nat.le_of_succ_le_succ he3))
  obtain ⟨hnot7, hnot37, hfinish⟩ := length253_abundance hN hq5 h316 h7 h19 h79 h86 h23 h47 h38
  have hclass (p : ℕ) (hp : p.Prime) (hne : p ≠ 293) (hpow : p^2 ∣ N) :
      N.factorization p = 2 ∨ 4 ≤ N.factorization p := by
    have he := Nat.even_iff.mp (ordinary_even hform hm hp hne)
    have hl := (hp.pow_dvd_iff_le_factorization hN.2.ne').mp hpow
    exact two_or_four he hl
  have h7exp : N.factorization 7 = 2 :=
    (hclass 7 (by decide) (by decide) h7).resolve_right
      (fun h => hnot7 (((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hN.2.ne').mpr h))
  have hcombine (p : ℕ) (hp : p.Prime) (hn : ¬ p ∣ qState.component) (he : N.factorization p = 2) :
      (qState.extend p 2).joined ∣ N :=
    joined_dvd (extend_valid hqstate hN.2.ne' hp hn (by rw [he])) hN
  have h713 := hcombine 7 (by decide) (by decide) h7exp
  have h19three := (by decide +kernel : 19^3 ∣ (qState.extend 7 2).joined).trans h713
  have h194 : 19^4 ∣ N := by
    have hp : Nat.Prime 19 := by decide
    have hl := (hp.pow_dvd_iff_le_factorization hN.2.ne').mp h19three
    have he := Nat.even_iff.mp (ordinary_even hform hm hp (by decide))
    exact (hp.pow_dvd_iff_le_factorization hN.2.ne').mpr
      (four_of_three he hl)
  have h234 : 23^4 ∣ N := by
    apply ((by decide : Nat.Prime 23).pow_dvd_iff_le_factorization hN.2.ne').mpr
    apply (hclass 23 (by decide) (by decide) h23).resolve_left
    intro he
    have hd := (by decide +kernel : 7^3 ∣ (qState.extend 23 2).joined).trans
      (hcombine 23 (by decide) (by decide) he)
    have hl := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hN.2.ne').mp hd
    rw [h7exp] at hl
    exact (by decide : ¬ 3 ≤ 2) hl
  have h474 : 47^4 ∣ N := by
    apply ((by decide : Nat.Prime 47).pow_dvd_iff_le_factorization hN.2.ne').mpr
    apply (hclass 47 (by decide) (by decide) h47).resolve_left
    intro he
    exact hnot37 ((by decide +kernel : 37 ∣ (qState.extend 47 2).joined).trans
      (hcombine 47 (by decide) (by decide) he))
  exact hfinish h194 h234 h474

/-- The length at 3 always avoids 5, and it also avoids 3 once the
3-exponent is at least four. -/
theorem small_lengths_at_three {N m : ℕ} (hN : N.Perfect) (hform : N = 293^5*m^2)
    (hcop : ¬ 293 ∣ m) :
    (¬ 5 ∣ N.factorization 3 + 1) ∧ (4 ≤ N.factorization 3 → ¬ 3 ∣ N.factorization 3 + 1) := by
  have hj := joined_dvd (euler_state_valid hN hform hcop) hN
  have h7 := (by decide +kernel : 7^2 ∣ (root.extend 293 5).joined).trans hj
  have h19 := (by decide +kernel : 19^2 ∣ (root.extend 293 5).joined).trans hj
  have h79 : 79^2 ∣ N := by
    have hp : Nat.Prime 79 := by decide
    have hm : m ≠ 0 := by intro h; exact hcop (h ▸ dvd_zero _)
    have hd := (by decide +kernel : 79 ∣ (root.extend 293 5).joined).trans hj
    have he := Nat.even_iff.mp (ordinary_even hform hm hp (by decide))
    have hl := (hp.dvd_iff_one_le_factorization hN.2.ne').mp hd
    exact (hp.pow_dvd_iff_le_factorization hN.2.ne').mpr (two_of_positive_even he hl)
  constructor
  · intro hlen
    have h := joined_dvd (extend_valid (root_valid N) hN.2.ne' (by decide : Nat.Prime 3)
      (by decide) (show 4+1 ∣ N.factorization 3+1 from hlen)) hN
    have h3 := (by decide +kernel : 3^4 ∣ (root.extend 3 4).joined).trans h
    have h11 := (by decide +kernel : 11^2 ∣ (root.extend 3 4).joined).trans h
    apply exclude_abundant_powers hN [(3,4),(7,2),(11,2),(19,2)]
      (by simp only [List.forall_mem_cons]; repeat' constructor <;> norm_num)
      (by decide +kernel) (by decide +kernel)
    simp only [List.forall_mem_cons]
    exact ⟨h3,h7,h11,h19,by simp⟩
  · intro he hlen
    have h := joined_dvd (extend_valid (root_valid N) hN.2.ne' (by decide : Nat.Prime 3)
      (by decide) (show 2+1 ∣ N.factorization 3+1 from hlen)) hN
    have h13 := (by decide +kernel : 13 ∣ (root.extend 3 2).joined).trans h
    have h3 := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hN.2.ne').mpr he
    apply exclude_abundant_powers hN [(3,4),(7,2),(13,1),(19,2),(79,2)]
      (by simp only [List.forall_mem_cons]; repeat' constructor <;> norm_num)
      (by decide +kernel) (by decide +kernel)
    simp only [List.forall_mem_cons]
    exact ⟨h3,h7,by simpa using h13,h19,h79,by simp⟩

end OddPerfect.Euler293
