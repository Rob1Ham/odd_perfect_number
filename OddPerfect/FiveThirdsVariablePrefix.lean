module

public import OddPerfect.FiveThirdsSixtyOneFourthLengthThree
public import OddPerfect.SpoofAbundancy
import all OddPerfect.FiveThirdsSixtyOneFourthLengthThree
import all OddPerfect.FiveThirdsSixtyOneFourLarge

/-!
# Residual index with variable exponent at 61

BRANCH_MAP: ROOT. Rule out at most three further high exponents when 131 and
21491 divide the number and the components at 5, 3 and 13 are exact. The
component at 61 is bounded between its fourth-power index and its limiting
index. The 3² component reserves one of the two available factors of 13.
-/

public section

namespace OddPerfect.FiveThirds

open Finset ArithmeticFunction

/-- Every supported prime outside the four named components. -/
@[expose] def variableResidual (N : ℕ) : Finset ℕ := N.primeFactors \ {3,5,13,61}

/-- Product of the actual abundancies of the residual prime powers. -/
@[expose] def variableIndex (N : ℕ) : ℚ :=
  ∏ p∈variableResidual N, componentAbundancy p (N.factorization p)

private theorem factor_mem {N p : ℕ} (h : N.factorization p≠0) : p∈N.primeFactors :=
  Finsupp.mem_support_iff.mpr h

/-- In the branch with exact components 5, 3² and 13², 61 is present with
exponent at least four. -/
theorem variable_sixty_one_ge_four {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    4≤N.factorization 61 := by
  have m := target hN (by decide : Nat.Prime 13) h13 p61 (by decide) (by decide)
  have hs := p61.factorization_pos_of_dvd hN.2.ne' (Nat.dvd_of_mem_primeFactors m)
  have ev := Nat.even_iff.mp (even_away_five ho hN h5 (by decide : 61≠5))
  have ne : N.factorization 61≠2 := fun he => (by decide : 61≠13)
    ((thirteen_unique_one_mod_three_square hN h5 h3 h13).mp ⟨m,he,by decide⟩)
  omega

/-- The index after removing the first three exact components is 65/61. -/
theorem variable_index_identity {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    componentAbundancy 61 (N.factorization 61)*variableIndex N=65/61 := by
  have h61 := variable_sixty_one_ge_four ho hN h5 h3 h13
  let f (p : ℕ) := componentAbundancy p (N.factorization p)
  let K : Finset ℕ := {3,5,13,61}
  have sub : K⊆N.primeFactors := by
    intro p hp
    simp only [K,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact factor_mem (by omega)
  have full : (∏ p∈N.primeFactors, f p)=2 := by
    apply prod_componentAbundancy_eq_two N.primeFactors id (fun p => N.factorization p)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    simp only [id_eq]
    rw [←Nat.prod_primeFactors_pow_factorization hN.2.ne']
    calc
      formalSigma N.primeFactors id (fun p => N.factorization p) = sigma 1 N := by
        rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hN.2.ne']
        apply prod_congr rfl
        intro p hp
        exact (sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)).symm
      _ = 2*N := by rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN
  have split : (∏ p∈K, f p)*variableIndex N=2 := by
    change (∏ p∈K, f p)*(∏ p∈N.primeFactors \ K, f p)=2
    rw [mul_comm,prod_sdiff sub,full]
  have fixed : (∏ p∈K, f p)=(122/65:ℚ)*f 61 := by
    have eq : componentAbundancy 3 2 * (componentAbundancy 5 1 * componentAbundancy 13 2) =
        (122/65:ℚ) := by decide +kernel
    simp only [K,prod_insert (by decide : 3∉({5,13,61}:Finset ℕ)),
      prod_insert (by decide : 5∉({13,61}:Finset ℕ)),prod_insert (by decide : 13∉({61}:Finset ℕ)),
      prod_singleton,f,h3,h5,h13]
    rw [←eq]
    ring
  rw [fixed,mul_assoc] at split
  change f 61*variableIndex N=65/61
  linarith

/-- Uniform two-sided bounds for any permitted exponent at 61. -/
theorem variable_index_bounds {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    3900/3721<variableIndex N ∧ variableIndex N≤2950753/2815321 := by
  have eq := variable_index_identity ho hN h5 h3 h13
  have pos : 0<variableIndex N := prod_pos fun p _ => zero_lt_one.trans_le (one_le_componentAbundancy p _)
  have hlow := (componentAbundancy_strictMono (by decide : 0<61)).monotone
    (variable_sixty_one_ge_four ho hN h5 h3 h13)
  have htop : componentAbundancy 61 (N.factorization 61)<(61/60:ℚ) := by
    convert componentAbundancy_lt_limit (by decide : 1<61) (N.factorization 61) using 1
    norm_num
  have L := mul_lt_mul_of_pos_right htop pos
  have H := mul_le_mul_of_nonneg_right hlow pos.le
  rw [eq] at L H
  rw [show componentAbundancy 61 4=(14076605/13845841:ℚ) by decide +kernel] at H
  constructor <;> linarith

/-- Only one residual component can supply 13. -/
theorem variable_thirteen_sources {N : ℕ} (hN : N.Perfect)
    (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) (s : Finset ℕ)
    (hs : s⊆variableResidual N) (hsrc : ∀ p∈s,13∣sigma 1 (p^N.factorization p)) :
    s.card≤1 := by
  have hnot : 3∉s := fun hm => (mem_sdiff.mp (hs hm)).2 (by decide)
  have hsub : insert 3 s⊆N.primeFactors := insert_subset (factor_mem (by omega)) (hs.trans sdiff_subset)
  have bound := card_le_factorization_of_sigma_sources hN (by decide : Odd 13) (by decide : Nat.Prime 13)
    (insert 3 s) hsub (by
      intro p hm
      rcases mem_insert.mp hm with rfl|hm
      · rw [h3,sigma_one_apply_prime_pow Nat.prime_three]; decide
      · exact hsrc _ hm)
  rw [card_insert_of_notMem hnot,h13] at bound
  omega

/-- Every residual prime is at least 29 as soon as 131 occurs. -/
theorem variable_prime_ge_29 {N p : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (h131 : 131∣N) (hm : p∈variableResidual N) : 29≤p := by
  have h131m : 131∈variableResidual N := mem_sdiff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨p131,h131,hN.2.ne'⟩,by decide⟩
  have hp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hm).1
  by_contra! hl
  have h23 : p≤23 := by
    by_contra! bottom
    have gap : ∀ q∈Icc 24 28, ¬Nat.Prime q := by decide +kernel
    exact gap p (mem_Icc.mpr ⟨bottom,by omega⟩) hp
  have minExp {q : ℕ} (hq : q∈variableResidual N) : 2≤N.factorization q := by
    have pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
    have pos := pr.factorization_pos_of_dvd hN.2.ne' (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hq).1)
    have nev : q≠5 := fun eq => (mem_sdiff.mp hq).2 (by rw [eq]; decide)
    have even := Nat.even_iff.mp (even_away_five ho hN h5 nev)
    omega
  let f (q : ℕ) := componentAbundancy q (N.factorization q)
  have cmp : componentAbundancy 23 2≤f p :=
    (componentAbundancy_antitone hp.pos h23 2).trans ((componentAbundancy_strictMono hp.pos).monotone (minExp hm))
  have cmp' : componentAbundancy 131 2≤f 131 :=
    (componentAbundancy_strictMono p131.pos).monotone (minExp h131m)
  have sub : ({p,131}:Finset ℕ)⊆variableResidual N :=
    insert_subset hm (singleton_subset_iff.mpr h131m)
  have lb := prod_le_prod_of_subset_of_one_le₀ (f:=f) sub
    (fun q _ => zero_le_one.trans (one_le_componentAbundancy q _))
    (fun q _ _ => one_le_componentAbundancy q _)
  rw [prod_insert (by simp; omega : p∉({131}:Finset ℕ)),prod_singleton] at lb
  have hi := (variable_index_bounds ho hN h5 h3 h13).2
  have lo := (mul_le_mul cmp cmp' (zero_le_one.trans (one_le_componentAbundancy _ _))
    (zero_le_one.trans (one_le_componentAbundancy _ _))).trans lb
  have bad : 2950753/2815321 < componentAbundancy 23 2*componentAbundancy 131 2 := by decide +kernel
  exact bad.not_ge (lo.trans hi)

/-- Any length at 61 divisible by five forces both named primes, independently
of how many copies of either prime the 61 component supplies. -/
theorem five_length_forces_named {N : ℕ} (hN : N.Perfect) (hl : 5∣N.factorization 61+1) :
    131∣N ∧ 21491∣N := by
  exact ⟨Nat.dvd_of_mem_primeFactors (length_target (k:=4) hN p61 p131 (by decide) (by decide) hl),
    Nat.dvd_of_mem_primeFactors (length_target (k:=4) hN p61 p21491 (by decide) (by decide) hl)⟩

end OddPerfect.FiveThirds
