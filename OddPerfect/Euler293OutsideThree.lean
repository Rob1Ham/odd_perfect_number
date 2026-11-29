module

public import OddPerfect.Euler293SupplierBudget
public import OddPerfect.ReciprocalValuation
import Mathlib.Tactic.NormNum.Prime

/-!
# An outside supplier of 3 at the Euler component 293⁵

BRANCH_MAP: A_GT1.
Closure: at exact exponent six on 3, the presence of 17 excludes every
candidate in which the Euler prime and the seven specified ordinary bases
supply all six copies of 3.
-/

public section
namespace OddPerfect.Euler293
open ArithmeticFunction IndexComponent Finset

set_option maxRecDepth 10000

private def obstructions := [31,37,43,109,127]
private def lowerDivisor (q : ℕ) : List (ℕ × ℕ) :=
  [(293,5),(3,6),(7,2),(17,2),(19,2),(79,2),(q,1)]

private theorem joined_at {N p e : ℕ} (hN : N.Perfect) (hp : p.Prime)
    (hL : e+1 ∣ N.factorization p+1) : (root.extend p e).joined ∣ N :=
  joined_dvd (extend_valid (root_valid N) hN.2.ne' hp (by simpa [root] using hp.not_dvd_one) hL) hN

private theorem missing_outputs {N m : ℕ} (hN : N.Perfect) (hf : N=293^5*m^2)
    (hq : ¬293 ∣ m) (h3 : N.factorization 3=6) (h17 : 17∣N) :
    ∀ q ∈ obstructions, ¬q∣N := by
  have hm : m ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  have square {p : ℕ} (hp : p.Prime) (hne : p≠293) (hd : p∣N) : p^2∣N := by
    apply (hp.pow_dvd_iff_le_factorization hN.2.ne').mpr
    have := Nat.even_iff.mp (ordinary_even hf hm hp hne)
    have := (hp.dvd_iff_one_le_factorization hN.2.ne').mp hd
    omega
  have hj := joined_dvd (euler_state_valid hN hf hq) hN
  have h7 := (by decide : 7^2 ∣ (root.extend 293 5).joined).trans hj
  have h19 := (by decide : 19^2 ∣ (root.extend 293 5).joined).trans hj
  have h79 := square (by decide : Nat.Prime 79) (by decide)
    ((by decide : 79 ∣ (root.extend 293 5).joined).trans hj)
  have hq5 : 293^5∣N := hf ▸ dvd_mul_right ..
  have h36 := (Nat.prime_three.pow_dvd_iff_le_factorization hN.2.ne').mpr h3.ge
  have cert : ∀ q ∈ obstructions,
      (∀ z ∈ lowerDivisor q, z.1.Prime) ∧
      (lowerDivisor q).Pairwise (fun z w => z.1 ≠ w.1) ∧
      2*listValue (lowerDivisor q) < listFormalSigma (lowerDivisor q) := by decide +kernel
  intro q hqmem hd
  obtain ⟨hp,distinct,excess⟩ := cert q hqmem
  apply exclude_abundant_powers hN _ hp distinct excess
  simp only [lowerDivisor,List.forall_mem_cons]
  exact ⟨hq5,h36,h7,square (by decide) (by decide) h17,h19,h79,by simpa using hd,by simp⟩

/-- These eight bases account for at most five of the six incoming factors of 3. -/
theorem outside_three_supplier_of_seventeen {N m : ℕ} (hN : N.Perfect)
    (hf : N=293^5*m^2) (hq : ¬293 ∣ m) (h3 : N.factorization 3=6) (h17 : 17∣N) :
    ∃ p ∈ N.primeFactors, p ∉ ({3,7,17,19,79,293,1093,86143} : Finset ℕ) ∧
      3 ∣ sigma 1 (p^N.factorization p) := by
  let w := fun p : ℕ => (sigma 1 (p^N.factorization p)).factorization 3
  let S : Finset ℕ := {3,7,17,19,79,293,1093,86143}
  have hm : m ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  have banned := missing_outputs hN hf hq h3 h17
  have blocks {p e q : ℕ} (hp : p.Prime) (ho : q∈obstructions)
      (hd : q∣(root.extend p e).joined) : ¬e+1 ∣ N.factorization p+1 :=
    fun hL => banned q ho (hd.trans (joined_at hN hp hL))
  have cap {p k : ℕ} (hp : p.Prime) (hpred : 3 ∣ p-1)
      (h : ¬3^(k+1) ∣ N.factorization p+1) : w p ≤ k := by
    change (sigma 1 (p^N.factorization p)).factorization 3 ≤ k
    rw [sigma_factorization_of_dvd_pred Nat.prime_three (by decide) hp hpred]
    by_contra! hgt
    exact h ((Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr hgt)
  have w7 : w 7≤1 := cap (by decide) (by decide) (blocks (e:=8) (q:=37) (by decide) (by decide) (by decide))
  have w19 : w 19≤0 := cap (by decide) (by decide) (blocks (e:=2) (q:=127) (by decide) (by decide) (by decide))
  have w79 : w 79≤0 := cap (by decide) (by decide) (blocks (e:=2) (q:=43) (by decide) (by decide) (by decide))
  have w86 : w 86143≤0 := cap (by norm_num) (by decide) (blocks (e:=2) (q:=31) (by norm_num) (by decide) (by decide))
  have w10 : w 1093≤2 := cap (by norm_num) (by decide) (blocks (e:=26) (q:=109) (by norm_num) (by decide) (by decide +kernel))
  have hqpr : Nat.Prime 293 := by norm_num
  have he293 : N.factorization 293=5 := by
    rw [hf, Nat.factorization_mul (by decide) (pow_ne_zero _ hm), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hq (hqpr.dvd_of_dvd_pow h)),
      Nat.add_zero, Nat.factorization_pow_self hqpr]
  have w293 : w 293≤2 := by
    change (sigma 1 (293^N.factorization 293)).factorization 3 ≤ 2
    rw [he293,sigma_one_apply_prime_pow hqpr]
    by_contra! hh
    have d := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mpr hh
    exact (by decide : ¬3^3 ∣ ∑ j ∈ range (5+1),293^j) d
  have w3 : w 3=0 := by
    unfold w
    rw [h3,sigma_one_apply_prime_pow Nat.prime_three]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  have w17 : w 17=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff (by decide : Nat.Prime 17) Nat.prime_three,
      ite_eq_right (by decide : ((17:ℕ) : ZMod 3) ≠ 1)] at hd
    have ord : orderOf ((17 : ℕ) : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [ord] at hd
    have := Nat.even_iff.mp (ordinary_even hf hm (by decide : Nat.Prime 17) (by decide))
    omega
  by_contra! no
  have eqCut : ∑ p ∈ N.primeFactors.filter (·∈S), w p = ∑ p ∈ N.primeFactors, w p := by
    apply sum_subset (filter_subset ..)
    intro p hp hnp
    have hn : p∉S := fun H => hnp (mem_filter.mpr ⟨hp,H⟩)
    exact Nat.factorization_eq_zero_of_not_dvd (no p hp hn)
  have sub : N.primeFactors.filter (·∈S) ⊆ S := fun p hp => (mem_filter.mp hp).2
  have total : 6 ≤ ∑ p ∈ S, w p := by
    calc
      6 = ∑ p ∈ N.primeFactors, w p := h3 ▸ factorization_eq_sum_sigma_factorizations hN (by decide : Odd 3) Nat.prime_three
      _ = _ := eqCut.symm
      _ ≤ _ := sum_le_sum_of_subset sub
  have ht : ∑ p ∈ S, w p = w 3+w 7+w 17+w 19+w 79+w 293+w 1093+w 86143 := by
    simp [S,add_assoc]
  rw [ht] at total
  omega

end OddPerfect.Euler293
