module

public import OddPerfect.FiveThirdsReturnBudget
public import OddPerfect.FiveThirdsReturnOrders
public import OddPerfect.FiveThirdsReturnRoots
public import OddPerfect.FiveThirdsSupportLimits
import Mathlib.Tactic.NormNum.Prime

/-!
# A large prime in every small fourth-power residual support

BRANCH_MAP: A1.
Closure: at most nine residual primes below seven trillion cannot return the
required 29 copies of 21491. The valuation capacity is at most 27.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem small_support_sum {S C : Finset ℕ} (hC : C ⊆ S) (hS : S.card ≤ 7)
    (w : ℕ → ℕ) (hc : ∀ p ∈ C, w p ≤ min 2 (C.card-1))
    (hd : ∀ p ∈ S \ C, w p ≤ 3 + min 2 C.card) : ∑ p ∈ S, w p ≤ 27 := by
  have hsmall := sum_le_card_nsmul C w (min 2 (C.card-1)) hc
  have hother := sum_le_card_nsmul (S \ C) w (3 + min 2 C.card) hd
  rw [smul_eq_mul] at hsmall hother
  rw [card_sdiff_of_subset hC] at hother
  have hsum := sum_sdiff hC (f := w)
  have hcard := card_le_card hC
  have check : ∀ n j : Fin 8, j.val ≤ n.val →
      (n.val-j.val)*(3+min 2 j.val) + j.val*min 2 (j.val-1) ≤ 27 := by decide +kernel
  have hn : S.card < 8 := by omega
  have hj : C.card < 8 := hcard.trans_lt hn
  exact hsum ▸ ((Nat.add_le_add hother hsmall).trans (check ⟨S.card,hn⟩ ⟨C.card,hj⟩ hcard))

/-- If the support has at most nine primes, at least one exceeds seven trillion. -/
theorem residual_large_prime_of_card_le_nine {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3 = 2)
    (hk : u.primeFactors.card ≤ 9) : ∃ P ∈ u.primeFactors, 7000000000000 < P := by
  by_contra! hbound
  let S := (u.primeFactors.erase 131).erase 21491
  let C := u.primeFactors.filter (fun q => q%21491=1)
  let w := fun p => (sigma 1 (p ^ u.factorization p)).factorization 21491
  have sub : C ⊆ S := by
    intro p hp
    obtain ⟨hp,hr⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨by rintro rfl; contradiction,hp⟩⟩
  have inc : S ⊆ u.primeFactors := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  obtain ⟨hfirst,hsecond⟩ := FiveThirdsCofactor.residual_forced_primes h
  have h131 : 131 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,hfirst,hu⟩
  have hr : 21491 ∈ u.primeFactors.erase 131 :=
    mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,hsecond,hu⟩⟩
  have hS : S.card ≤ 7 := by
    dsimp [S]; rw [card_erase_of_mem hr,card_erase_of_mem h131]; omega
  have hcap := small_support_sum sub hS w (by
    intro p hp
    have hpf : p ∈ u.primeFactors := (mem_filter.mp hp).1
    have hlen := return_length_le_targets hu h hpf
    change _ ≤ (C.erase p).card at hlen
    rw [card_erase_of_mem hp] at hlen
    exact (return_component_weight_of_one (Nat.prime_of_mem_primeFactors hpf)
      (e := u.factorization p) (mem_filter.mp hp).2).le.trans
      (le_min (return_length_le_two hu h hpf hbound) hlen)) (by
    intro p hp
    have hpf := inc (mem_sdiff.mp hp).1
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hbase := return_fourth_power_not_dvd hprime.one_lt (hbound p hpf)
    have hpow : 1 < p^10745 := one_lt_pow₀ hprime.one_lt (by decide)
    rw [(by norm_num : Nat.Prime 21491).pow_dvd_iff_le_factorization (by omega)] at hbase
    have hlen := return_length_le_targets hu h hpf
    change _ ≤ (C.erase p).card at hlen
    rw [erase_eq_of_notMem (mem_sdiff.mp hp).2] at hlen
    exact (return_component_weight_le hprime (Nat.isSquare_iff_even_factorization.mp hsq _ hprime)).trans
      (Nat.add_le_add (by omega) (le_min (return_length_le_two hu h hpf hbound) hlen)))
  exact (by decide : ¬29 ≤ 27) ((residual_return_demand hu hsq h hs).trans hcap)

/-- Both ends of any support of size at most nine are constrained simultaneously. -/
theorem residual_small_support_extremes {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hk : u.primeFactors.card ≤ 9) :
    (∃ q ∈ u.primeFactors, q ≤ 113) ∧ (∃ P ∈ u.primeFactors, 7000000000000 < P) := by
  obtain ⟨P,hP,hbig⟩ := residual_large_prime_of_card_le_nine hu hsq h hs hk
  exact ⟨residual_small_prime_of_large_prime hu h hs hk hP hbig, P,hP,hbig⟩

end OddPerfect.FiveThirds
