module

public import OddPerfect.FiveThirdsThirteenSquareTail
import OddPerfect.FiveThirdsElevenJointSupply
import OddPerfect.Reciprocity
import OddPerfect.Euler
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# At least three further large prime powers when 61 has exponent four

BRANCH_MAP: ROOT, five-thirds with exact 3², 13², 61⁴. The 131 and 21491
targets each force large components. If 21491 has exponent above two, the
valuation budget at 21491 forces a further large supplier outside the 131 chain.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p131 : Nat.Prime 131 := by norm_num
private theorem p21491 : Nat.Prime 21491 := by norm_num
private instance : Fact (Nat.Prime 21491) := ⟨p21491⟩
private theorem p17293 : Nat.Prime 17293 := by norm_num
private theorem p421 : Nat.Prime 421 := by norm_num
private theorem p1097113 : Nat.Prime 1097113 := by norm_num

private theorem even_away_five {N : ℕ} (ho : Odd N) (hN : N.Perfect) (h5 : N.factorization 5=1)
    {p : ℕ} (hp : p≠5) : Even (N.factorization p) := by
  obtain ⟨q,_,_,_,hall⟩ := euler_exponents ho hN
  have hq : q=5 := by
    by_contra hn
    have he := Nat.even_iff.mp (hall 5 (fun heq => hn heq.symm))
    omega
  exact hall p (hq ▸ hp)

private theorem target {N p e r : ℕ} (hN : N.Perfect) (hp : p.Prime) (he : N.factorization p=e)
    (hr : r.Prime) (ho : Odd r) (hd : r ∣ ∑ j ∈ range (e+1), p^j) : r∈N.primeFactors := by
  apply Nat.mem_primeFactors.mpr
  refine ⟨hr,dvd_perfect_of_exact_prime_pow (k:=e) hN hp ?_ ?_ hr ho ?_,hN.2.ne'⟩
  · exact (hp.pow_dvd_iff_le_factorization hN.2.ne').mpr he.ge
  · rw [hp.pow_dvd_iff_le_factorization hN.2.ne']; omega
  · rwa [←sigma_one_apply,sigma_one_apply_prime_pow hp]

private abbrev extra (N : ℕ) := N.primeFactors.filter fun p =>
  p∉({3,5,13,61} : Finset ℕ) ∧ 4≤N.factorization p

private theorem large_of_not_square {N p : ℕ} (ho : Odd N) (hN : N.Perfect) (h5 : N.factorization 5=1)
    (hm : p∈N.primeFactors) (haway : p∉({3,5,13,61} : Finset ℕ)) (h2 : N.factorization p≠2) :
    p∈extra N := by
  have hn : p≠5 := fun he => haway (by simp [he])
  have hev := Nat.even_iff.mp (even_away_five ho hN h5 hn)
  have pos := (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd hN.2.ne' (Nat.dvd_of_mem_primeFactors hm)
  exact mem_filter.mpr ⟨hm,haway,by omega⟩

private theorem split_large {N p : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (hm : p∈N.primeFactors) (haway : p∉({3,5,13,61} : Finset ℕ)) (hres : p%3=1) :
    p∈extra N :=
  large_of_not_square ho hN h5 hm haway fun he => haway (by
    have eq := (thirteen_unique_one_mod_three_square hN h5 h3 h13).mp ⟨hm,he,hres⟩
    simp [eq])

private theorem no_other_target {w : ℕ} (hw : w=131 ∨ w=17293) :
    ¬IsSquare (w : ZMod 21491) := by
  rcases hw with rfl|rfl <;>
    rw [ZMod.euler_criterion 21491 (by decide +kernel)] <;> decide +kernel

private theorem other_supplier {N : ℕ} (hN : N.Perfect) (h61 : N.factorization 61=4)
    (hhigh : 4≤N.factorization 21491) :
    ∃ p∈N.primeFactors, p≠61 ∧ 21491 ∣ sigma 1 (p^N.factorization p) := by
  by_contra! hn
  have val := factorization_eq_sum_sigma_factorizations hN (by decide : Odd 21491) p21491
  rw [sum_eq_single 61] at val
  · rw [h61,sigma_one_apply_prime_pow p61] at val
    have hv : (∑ j ∈ range (4+1), (61:ℕ)^j).factorization 21491=1 := by decide +kernel
    omega
  · intro p hm hp
    exact Nat.factorization_eq_zero_of_not_dvd (hn p hm hp)
  · intro hm
    exact (hm (by
      change 61∈N.factorization.support
      exact Finsupp.mem_support_iff.mpr (by omega))).elim

private theorem three_of_mem {N a b c : ℕ} (ha : a∈extra N) (hb : b∈extra N) (hc : c∈extra N)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) : 3≤(extra N).card := by
  have sub : ({a,b,c}:Finset ℕ) ⊆ extra N := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  simpa [hab,hac,hbc] using card_le_card sub

/-- For every odd perfect number in the stated five-thirds branch, three
distinct primes beyond 3, 5, 13, and 61 have exact exponent at least four. -/
theorem sixty_one_four_forces_three_further_large {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (h61 : N.factorization 61=4) :
    3 ≤ (N.primeFactors.filter fun p => p∉({3,5,13,61}:Finset ℕ) ∧ 4≤N.factorization p).card := by
  have m131 := target hN p61 h61 p131 (by decide) (by decide)
  have m21491 := target hN p61 h61 p21491 (by decide) (by decide)
  obtain ⟨w,wm,hw⟩ : ∃ w∈extra N, w=131 ∨ w=17293 := by
    by_cases sq : N.factorization 131=2
    · have m := target hN p131 sq p17293 (by decide) (by decide)
      exact ⟨17293, split_large ho hN h5 h3 h13 m (by decide) (by decide),Or.inr rfl⟩
    · exact ⟨131,large_of_not_square ho hN h5 m131 (by decide) sq,Or.inl rfl⟩
  by_cases sq : N.factorization 21491=2
  · have m1 := target hN p21491 sq p421 (by decide) (by decide)
    have m2 := target hN p21491 sq p1097113 (by decide) (by decide)
    exact three_of_mem wm (split_large ho hN h5 h3 h13 m1 (by decide) (by decide))
      (split_large ho hN h5 h3 h13 m2 (by decide) (by decide)) (by omega) (by omega) (by decide)
  have mh := large_of_not_square ho hN h5 m21491 (by decide) sq
  obtain ⟨p,hm,h61',hd⟩ := other_supplier hN h61 (mem_filter.mp mh).2.2
  have hp := Nat.prime_of_mem_primeFactors hm
  have haway : p∉({3,5,13,61} : Finset ℕ) := by
    intro h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · rw [h3,sigma_one_apply_prime_pow Nat.prime_three] at hd
      exact (by decide : ¬21491 ∣ ∑ j ∈ range (2+1), (3:ℕ)^j) hd
    · rw [h5,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] at hd
      exact (by decide : ¬21491 ∣ ∑ j ∈ range (1+1), (5:ℕ)^j) hd
    · rw [h13,sigma_one_apply_prime_pow (by decide : Nat.Prime 13)] at hd
      exact (by decide : ¬21491 ∣ ∑ j ∈ range (2+1), (13:ℕ)^j) hd
    · exact h61' rfl
  have pLarge := large_of_not_square ho hN h5 hm haway (by
    intro he
    rw [he] at hd
    exact two_mod_three_not_dvd_square_sigma p21491 (by decide) hp hd)
  have hp21491 : p≠21491 := by
    rintro rfl
    rw [sigma_one_apply_prime_pow p21491,geom_sum_succ] at hd
    exact p21491.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hd)
  have hpw : p≠w := by
    rintro rfl
    have hp5 : p≠5 := by omega
    exact no_other_target hw (isSquare_of_dvd_sigma_even hp p21491 (even_away_five ho hN h5 hp5) hd)
  exact three_of_mem pLarge wm mh hpw hp21491 (by omega)

/-- Including 61 itself gives at least four prime components of exponent four
or more in the full number. -/
theorem sixty_one_four_forces_four_large {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (h61 : N.factorization 61=4) :
    4 ≤ (N.primeFactors.filter fun p => 4≤N.factorization p).card := by
  have lower := sixty_one_four_forces_three_further_large ho hN h5 h3 h13 h61
  change 3≤(extra N).card at lower
  have hm : 61∈N.primeFactors := Finsupp.mem_support_iff.mpr (by
    change N.factorization 61≠0
    omega)
  have hnot : 61∉extra N := fun hx => (mem_filter.mp hx).2.1 (by decide)
  have hsub : insert 61 (extra N) ⊆ N.primeFactors.filter (fun p => 4≤N.factorization p) := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hh
    · exact mem_filter.mpr ⟨hm,h61.ge⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hh).1,(mem_filter.mp hh).2.2⟩
  have count := card_le_card hsub
  rw [card_insert_of_notMem hnot] at count
  omega

end OddPerfect.FiveThirds
