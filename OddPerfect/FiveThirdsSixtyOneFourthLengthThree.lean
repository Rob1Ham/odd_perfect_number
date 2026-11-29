module

public import OddPerfect.FiveThirdsSixtyOneFourLarge
import all OddPerfect.FiveThirdsSixtyOneFourLarge
import OddPerfect.IndexComponent
import OddPerfect.FiveThirdsElevenJointSupply
import OddPerfect.Reciprocity
import Mathlib.FieldTheory.Finite.Basic

/-!
# Five large exponents when the length at 21491 is a multiple of three

BRANCH_MAP: ROOT, five-thirds with 3², 13², 61⁴. The short length at 21491
forces 421 and 1097113. Either already has a further large target if it
supplies 21491. The valuation budget requires a supplier beyond 61.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private theorem length_target {N p k q : ℕ} (hN : N.Perfect) (hp : p.Prime) (hq : q.Prime)
    (ho : Odd q) (hs : q ∣ ∑ j∈range (k+1),p^j) (hl : k+1 ∣ N.factorization p+1) :
    q∈N.primeFactors := by
  apply target hN hp rfl hq ho
  rw [←sigma_one_apply_prime_pow hp]
  apply dvd_trans _ (IndexComponent.sigma_dvd_of_length_dvd hp hl)
  rwa [sigma_one_apply_prime_pow hp]

private theorem seven_length_of_supply {p e : ℕ} (hp : p.Prime) (hcase : p=421 ∨ p=1097113)
    (hd : 21491 ∣ sigma 1 (p^e)) : 7 ∣ e+1 := by
  have hn0 : (p : ZMod 21491) ≠ 0 := by rcases hcase with rfl|rfl <;> decide +kernel
  have hn1 : (p : ZMod 21491) ≠ 1 := by rcases hcase with rfl|rfl <;> decide +kernel
  have hn3070 : (p : ZMod 21491)^3070 ≠ 1 := by rcases hcase with rfl|rfl <;> decide +kernel
  rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff hp p21491,ite_eq_right hn1] at hd
  by_contra hn
  have cop := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hn
  have hg : orderOf (p : ZMod 21491) ∣ 7*3070 := ZMod.orderOf_dvd_card_sub_one hn0
  exact hn3070 (orderOf_dvd_iff_pow_eq_one.mp ((cop.coprime_dvd_right hd).symm.dvd_of_dvd_mul_left hg))

private theorem four_of_mem {N a b c d : ℕ}
    (ha : a∈extra N) (hb : b∈extra N) (hc : c∈extra N) (hd : d∈extra N)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    4≤(extra N).card := by
  have sub : ({a,b,c,d}:Finset ℕ) ⊆ extra N := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,hb,hc,hd⟩
  simpa [hab,hac,had,hbc,hbd,hcd] using card_le_card sub

/-- An odd target with more valuation than a single component supplies must
have a second source. -/
private theorem exists_other_source {N r p : ℕ} (hN : N.Perfect) (hr : r.Prime) (ho : Odd r)
    (hm : p∈N.primeFactors)
    (hlt : (sigma 1 (p^N.factorization p)).factorization r < N.factorization r) :
    ∃ q∈N.primeFactors, q≠p ∧ r ∣ sigma 1 (q^N.factorization q) := by
  by_contra! hn
  have hval := factorization_eq_sum_sigma_factorizations hN ho hr
  rw [sum_eq_single p (fun q hq hnq => Nat.factorization_eq_zero_of_not_dvd (hn q hq hnq))
    (fun h => (h hm).elim)] at hval
  omega

/-- Every odd perfect number in this length class has at least four large
components outside the prescribed primes, without any limit on the support. -/
theorem sixty_one_four_three_length_four_further_large {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (h61 : N.factorization 61=4) (hlen : 3 ∣ N.factorization 21491+1) :
    4 ≤ (N.primeFactors.filter fun p => p∉({3,5,13,61}:Finset ℕ) ∧ 4≤N.factorization p).card := by
  have m131 := target hN p61 h61 p131 (by decide) (by decide)
  have hi421 := split_large ho hN h5 h3 h13
    (length_target (k:=2) hN p21491 p421 (by decide) (by decide) hlen) (by decide) (by decide)
  have hi109 := split_large ho hN h5 h3 h13
    (length_target (k:=2) hN p21491 p1097113 (by decide) (by decide) hlen) (by decide) (by decide)
  obtain ⟨w,hw,hcases⟩ : ∃ w∈extra N, w=131 ∨ w=17293 := by
    by_cases hs : N.factorization 131=2
    · have hm := target hN p131 hs p17293 (by decide) (by decide)
      exact ⟨17293,split_large ho hN h5 h3 h13 hm (by decide) (by decide),Or.inr rfl⟩
    · exact ⟨131,large_of_not_square ho hN h5 m131 (by decide) hs,Or.inl rfl⟩
  have result (p : ℕ) (hp : p∈extra N) (hw' : p≠w) (h421 : p≠421) (h109 : p≠1097113) :
      4 ≤ (extra N).card :=
    four_of_mem hp hw hi421 hi109 hw' h421 h109 (by omega) (by omega) (by decide)
  have hm61 : 61∈N.primeFactors := Finsupp.mem_support_iff.mpr (by
    change N.factorization 61≠0
    omega)
  have hcost : (sigma 1 (61^N.factorization 61)).factorization 21491=1 := by
    rw [h61,sigma_one_apply_prime_pow p61]
    decide +kernel
  obtain ⟨p,hm,hp61,hd⟩ := exists_other_source hN p21491 (by decide) hm61 (by omega)
  by_cases h421 : p=421
  · subst p
    have hl := seven_length_of_supply p421 (Or.inl rfl) hd
    have hm7 := length_target (k:=6) hN p421 (by decide : Nat.Prime 7) (by decide) (by decide) hl
    exact result 7 (split_large ho hN h5 h3 h13 hm7 (by decide) (by decide)) (by omega) (by decide) (by decide)
  by_cases h109 : p=1097113
  · subst p
    have hl := seven_length_of_supply p1097113 (Or.inr rfl) hd
    have hm43 := length_target (k:=6) hN p1097113 (by decide : Nat.Prime 43) (by decide) (by decide +kernel) hl
    exact result 43 (split_large ho hN h5 h3 h13 hm43 (by decide) (by decide)) (by omega) (by decide) (by decide)
  have hp := Nat.prime_of_mem_primeFactors hm
  have haway : p∉({3,5,13,61}:Finset ℕ) := by
    intro h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · rw [h3,sigma_one_apply_prime_pow Nat.prime_three] at hd
      exact (by decide : ¬21491 ∣ ∑ j ∈ range (2+1), (3:ℕ)^j) hd
    · rw [h5,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] at hd
      exact (by decide : ¬21491 ∣ ∑ j ∈ range (1+1), (5:ℕ)^j) hd
    · rw [h13,sigma_one_apply_prime_pow (by decide : Nat.Prime 13)] at hd
      exact (by decide : ¬21491 ∣ ∑ j ∈ range (2+1), (13:ℕ)^j) hd
    · exact hp61 rfl
  have hlarge := large_of_not_square ho hN h5 hm haway (by
    intro he
    rw [he] at hd
    exact two_mod_three_not_dvd_square_sigma p21491 (by decide) hp hd)
  apply result p hlarge _ h421 h109
  rintro rfl
  exact no_other_target hcases (isSquare_of_dvd_sigma_even hp p21491
    (even_away_five ho hN h5 (by omega)) hd)

/-- Counting 61 itself, every such odd perfect number has at least five
prime factors of exponent four or higher. -/
theorem sixty_one_four_three_length_five_large {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (h61 : N.factorization 61=4) (hlen : 3 ∣ N.factorization 21491+1) :
    5 ≤ (N.primeFactors.filter fun p => 4≤N.factorization p).card := by
  have lower := sixty_one_four_three_length_four_further_large ho hN h5 h3 h13 h61 hlen
  change 4≤(extra N).card at lower
  have hm : 61∈N.primeFactors := Finsupp.mem_support_iff.mpr (by
    change N.factorization 61≠0
    omega)
  have hnot : 61∉extra N := fun hx => (mem_filter.mp hx).2.1 (by decide)
  have sub : insert 61 (extra N) ⊆ N.primeFactors.filter (fun p => 4≤N.factorization p) := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hh
    · exact mem_filter.mpr ⟨hm,h61.ge⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hh).1,(mem_filter.mp hh).2.2⟩
  have count := card_le_card sub
  rw [card_insert_of_notMem hnot] at count
  omega

end OddPerfect.FiveThirds
