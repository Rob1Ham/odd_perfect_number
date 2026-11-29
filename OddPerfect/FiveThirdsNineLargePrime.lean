module

public import OddPerfect.FiveThirdsLengthThirtyOne
import Mathlib.Tactic.NormNum.Prime

/-!
# A prime exceeding 10³¹ with at most nine residual prime factors

BRANCH_MAP: A1.
Closure: a residual support with at most nine primes below the cutoff supplies
at most 50 copies of 21491, while the exact residual equation requires 51.
-/
public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem capacity {S C : Finset ℕ} {a : ℕ} (ha : a∈S) (hC : C ⊆ S.erase a)
    (hS : S.card≤7) (w : ℕ → ℕ) (hl : w a ≤ 2+C.card)
    (hc : ∀ p ∈ C, w p ≤ C.card-1)
    (hd : ∀ p ∈ (S.erase a) \ C, w p ≤ 8+C.card) : ∑ p ∈ S,w p ≤ 50 := by
  have H := sum_le_card_nsmul C w (C.card-1) hc
  have G := sum_le_card_nsmul ((S.erase a) \ C) w (8+C.card) hd
  rw [smul_eq_mul] at H G
  rw [card_sdiff_of_subset hC,card_erase_of_mem ha] at G
  have total := sum_sdiff hC (f:=w)
  have all := sum_erase_add S w ha
  have hcard := card_le_card hC
  rw [card_erase_of_mem ha] at hcard
  have tab : ∀ n j : Fin 8, j.val ≤ n.val-1 → 0 < n.val →
      (n.val-1-j.val)*(8+j.val) + j.val*(j.val-1) + (2+j.val) ≤ 50 := by decide +kernel
  have pos := card_pos.mpr ⟨a,ha⟩
  rw [← all,← total]
  exact (Nat.add_le_add (Nat.add_le_add G H) hl).trans
    (tab ⟨S.card,by omega⟩ ⟨C.card,by omega⟩ hcard pos)

/-- The bound applies to every least-prime choice, including nine-prime supports. -/
theorem residual_prime_gt_ten_pow_thirty_one {u : ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) (hk : u.primeFactors.card≤9) :
    ∃ P ∈ u.primeFactors, 10^31 < P := by
  by_contra! hbound
  obtain ⟨a,ha,has⟩ := (residual_small_support_extremes hu hsq h hs hk).1
  let S := (u.primeFactors.erase 131).erase 21491
  let C := u.primeFactors.filter (fun p => p%21491=1)
  let w := fun p => (sigma 1 (p^u.factorization p)).factorization 21491
  have hpa := Nat.prime_of_mem_primeFactors ha
  have haR : a%21491 ≠ 1 := by rw [Nat.mod_eq_of_lt (by omega)]; exact hpa.ne_one
  have has' : a∈S := mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,ha⟩⟩
  have haC : a∉C := fun hm => haR (mem_filter.mp hm).2
  have sub : C ⊆ S.erase a := by
    intro p hp
    obtain ⟨hm,hr⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr
      ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨by rintro rfl; contradiction,hm⟩⟩⟩
  obtain ⟨h1,h2⟩ := FiveThirdsCofactor.residual_forced_primes h
  have h131 : 131∈u.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h1,hu⟩
  have hr : 21491∈u.primeFactors.erase 131 := mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,h2,hu⟩⟩
  have hSc : S.card≤7 := by dsimp [S]; rw [card_erase_of_mem hr,card_erase_of_mem h131]; omega
  have bound {p k : ℕ} (hp : p∈u.primeFactors) (hn : p∉C) (hh : ¬21491^(k+1) ∣ p^10745-1) :
      w p ≤ k+C.card := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have pp : 1<p^10745 := one_lt_pow₀ prime.one_lt (by decide)
    rw [(by norm_num : Nat.Prime 21491).pow_dvd_iff_le_factorization (by omega)] at hh
    have len := return_length_le_targets hu h hp
    change _ ≤ (C.erase p).card at len
    rw [erase_eq_of_notMem hn] at len
    exact (return_component_weight_le prime (Nat.isSquare_iff_even_factorization.mp hsq _ prime)).trans
      (Nat.add_le_add (by omega) len)
  have hcap := capacity has' sub hSc w (bound ha haC (return_third_power_not_dvd hpa.one_lt (by omega))) (by
    intro p hp
    have hu' := (mem_filter.mp hp).1
    have len := return_length_le_targets hu h hu'
    change _ ≤ (C.erase p).card at len
    rw [card_erase_of_mem hp] at len
    exact (return_component_weight_of_one (Nat.prime_of_mem_primeFactors hu') (e:=u.factorization p)
      (mem_filter.mp hp).2).le.trans len) (by
    intro p hp
    have hpS := mem_of_mem_erase (mem_sdiff.mp hp).1
    have hu' := mem_of_mem_erase (mem_of_mem_erase hpS)
    exact bound hu' (mem_sdiff.mp hp).2
      (return_ninth_power_not_dvd (Nat.prime_of_mem_primeFactors hu').one_lt (hbound p hu')))
  exact (by decide : ¬51≤50) ((residual_return_demand_fifty_one hu hsq h hs hk).trans hcap)

end OddPerfect.FiveThirds
