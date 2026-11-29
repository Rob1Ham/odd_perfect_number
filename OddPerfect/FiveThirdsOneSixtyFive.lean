module

public import OddPerfect.FiveThirdsElevenJointSupply
public import OddPerfect.SpoofAbundancy
import OddPerfect.FiveThirdsVariablePrefix
import all OddPerfect.FiveThirdsSixtyOneFourthLengthThree
import all OddPerfect.FiveThirdsSixtyOneFourLarge
import all OddPerfect.Primitive
import OddPerfect.Valuations

/-!
# Three prime fourth powers for an odd perfect multiple of 165

BRANCH_MAP: ROOT. Closure argument: exclude every odd perfect number divisible by
165 with at most two distinct prime fourth powers. The third prime actually
supplies 11. The argument uses the order of three modulo 11³ and four explicit
abundancy comparisons.
-/

public section

namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

private theorem eleven_prime : Nat.Prime 11 := by decide

/-- Lower component exponents in any finite selection give a necessary index bound. -/
private theorem index_bound {N : ℕ} (hN : N.Perfect) (S : Finset ℕ) (e : ℕ → ℕ)
    (hv : ∀ p∈S, 0<e p ∧ e p≤N.factorization p) : (∏ p∈S,componentAbundancy p (e p))≤2 := by
  let f (p : ℕ) := componentAbundancy p (N.factorization p)
  have sub : S⊆N.primeFactors := fun p hm => Finsupp.mem_support_iff.mpr (by
    change N.factorization p≠0
    obtain ⟨h,h'⟩ := hv p hm
    omega)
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
  rw [←full]
  apply le_trans (b:=∏p∈S,f p)
  · apply prod_le_prod₀ (fun p _ => zero_le_one.trans (one_le_componentAbundancy p _))
    exact fun p hp => (componentAbundancy_strictMono (Nat.prime_of_mem_primeFactors (sub hp)).pos).monotone (hv p hp).2
  · exact prod_le_prod_of_subset_of_one_le₀ sub (fun p _ => zero_le_one.trans (one_le_componentAbundancy p _))
      (fun p _ _ => one_le_componentAbundancy p _)

private theorem no_thirteen {N : ℕ} (hN : N.Perfect)
    (v3 : 2≤N.factorization 3) (v5 : 1≤N.factorization 5) (v11 : 2≤N.factorization 11) (v13 : 1≤N.factorization 13) : False := by
  let e (q : ℕ) := if q=3 then 2 else if q=5 then 1 else if q=11 then 2 else 1
  have bound := index_bound hN {3,5,11,13} e (by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> simp [e] <;> omega)
  exact (by decide +kernel : ¬ (∏ q∈({3,5,11,13}:Finset ℕ), componentAbundancy q (e q))≤2) bound

private theorem no_five_squared {N : ℕ} (hN : N.Perfect)
    (v3 : 4≤N.factorization 3) (v5 : 2≤N.factorization 5) (v11 : 2≤N.factorization 11) : False := by
  let e (q : ℕ) := if q=3 then 4 else if q=5 then 2 else 2
  have bound := index_bound hN {3,5,11} e (by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> simp [e] <;> omega)
  exact (by decide +kernel : ¬ (∏ q∈({3,5,11}:Finset ℕ), componentAbundancy q (e q))≤2) bound

private theorem no_seven {N : ℕ} (hN : N.Perfect)
    (v3 : 2≤N.factorization 3) (v5 : 1≤N.factorization 5) (v7 : 2≤N.factorization 7) : False := by
  let e (q : ℕ) := if q=3 then 2 else if q=5 then 1 else 2
  have bound := index_bound hN {3,5,7} e (by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> simp [e] <;> omega)
  exact (by decide +kernel : ¬ (∏ q∈({3,5,7}:Finset ℕ), componentAbundancy q (e q))≤2) bound

private theorem no_twenty_three {N : ℕ} (hN : N.Perfect)
    (v3 : 4≤N.factorization 3) (v5 : 1≤N.factorization 5) (v11 : 2≤N.factorization 11) (v23 : 2≤N.factorization 23) : False := by
  let e (q : ℕ) := if q=3 then 4 else if q=5 then 1 else if q=11 then 2 else 2
  have bound := index_bound hN {3,5,11,23} e (by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> simp [e] <;> omega)
  exact (by decide +kernel : ¬ (∏ q∈({3,5,11,23}:Finset ℕ), componentAbundancy q (e q))≤2) bound

private theorem even_at_three_mod_four {N p : ℕ} (ho : Odd N) (hN : N.Perfect) (hr : p%4=3) :
    Even (N.factorization p) := by
  obtain ⟨q,_,hmod,_,away⟩ := euler_exponents ho hN
  exact away p (by omega)

private theorem at_least_two {N p : ℕ} (ho : Odd N) (hN : N.Perfect) (hp : p.Prime)
    (hr : p%4=3) (hd : p∣N) : 2≤N.factorization p := by
  have ev := Nat.even_iff.mp (even_at_three_mod_four ho hN hr)
  have pos := hp.factorization_pos_of_dvd hN.2.ne' hd
  omega

/-- The three specified primes force an exact 5 and high exponents at both 3 and 11. -/
theorem one_sixty_five_exponents {N : ℕ} (ho : Odd N) (hN : N.Perfect) (hd : 165∣N) :
    N.factorization 5=1 ∧ 4≤N.factorization 3 ∧ 4≤N.factorization 11 := by
  have v3 := at_least_two ho hN Nat.prime_three (by decide) ((by decide : 3∣165).trans hd)
  have v11 := at_least_two ho hN eleven_prime (by decide) ((by decide : 11∣165).trans hd)
  have v5 := (by decide : Nat.Prime 5).factorization_pos_of_dvd hN.2.ne' ((by decide : 5∣165).trans hd)
  have three : 4≤N.factorization 3 := by
    by_contra! small
    have e := Nat.even_iff.mp (even_at_three_mod_four (p:=3) ho hN (by decide))
    have two : N.factorization 3=2 := by omega
    have mem := target hN Nat.prime_three two (by decide : Nat.Prime 13) (by decide) (by decide)
    exact no_thirteen hN v3 v5 v11
      ((Nat.prime_of_mem_primeFactors mem).factorization_pos_of_dvd hN.2.ne' (Nat.dvd_of_mem_primeFactors mem))
  have five : N.factorization 5=1 := by
    by_contra hn
    exact no_five_squared hN three (by omega) v11
  refine ⟨five,three,?_⟩
  by_contra! small
  have e := Nat.even_iff.mp (even_at_three_mod_four (p:=11) ho hN (by decide))
  have two : N.factorization 11=2 := by omega
  have seven := target hN eleven_prime two (by decide : Nat.Prime 7) (by decide) (by decide)
  exact no_seven hN v3 v5 (at_least_two ho hN (by decide : Nat.Prime 7) (by decide) (Nat.dvd_of_mem_primeFactors seven))

private theorem order_three_eleven_cube : orderOf (3:ZMod 1331)=55 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel)
  intro p hp hd
  rw [show (55:ℕ)=5*11 by decide] at hd
  rcases hp.dvd_mul.mp hd with h5 | h11
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp eleven_prime).mp h11
    decide +kernel

/-- Three copies of 11 at the component of three would force a 23 component,
already inconsistent with 5, 3⁴ and 11². -/
theorem one_sixty_five_three_supply_le_two {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : 1≤N.factorization 5) (h3 : 4≤N.factorization 3) (h11 : 2≤N.factorization 11) :
    (sigma 1 (3^N.factorization 3)).factorization 11≤2 := by
  by_contra! high
  have hd := (eleven_prime.pow_dvd_iff_le_factorization
    (sigma_pos 1 _ (pow_ne_zero _ Nat.prime_three.ne_zero)).ne').mpr high
  change 1331∣sigma 1 (3^N.factorization 3) at hd
  rw [sigma_one_apply_prime_pow Nat.prime_three] at hd
  have len := orderOf_dvd_of_pow_eq_one (pow_eq_one_of_dvd_geom_sum hd)
  change orderOf (3:ZMod 1331) ∣ N.factorization 3+1 at len
  rw [order_three_eleven_cube] at len
  have out := length_target (k:=10) hN Nat.prime_three (by decide : Nat.Prime 23)
    (by decide) (by decide +kernel) ((by decide : 11∣55).trans len)
  exact no_twenty_three hN h3 h5 h11 (at_least_two ho hN (by decide : Nat.Prime 23) (by decide)
    (Nat.dvd_of_mem_primeFactors out))

private theorem no_self_eleven (e : ℕ) : ¬11∣sigma 1 (11^e) := by
  rw [sigma_one_apply_prime_pow eleven_prime,geom_sum_succ]
  exact fun h => eleven_prime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr h)

/-- For an odd perfect multiple of 165, at least one prime outside 3, 5 and 11
has exponent at least four and contributes an additional copy of 11. -/
theorem one_sixty_five_external_supplier {N : ℕ} (ho : Odd N) (hN : N.Perfect) (hd : 165∣N) :
    ∃ p∈N.primeFactors, p≠3 ∧ p≠5 ∧ p≠11 ∧ 4≤N.factorization p ∧
      11∣sigma 1 (p^N.factorization p) := by
  obtain ⟨five,three,eleven⟩ := one_sixty_five_exponents ho hN hd
  have low := one_sixty_five_three_supply_le_two ho hN (by omega) three (by omega)
  by_contra! none
  have total := factorization_eq_sum_sigma_factorizations hN (by decide : Odd 11) eleven_prime
  have eq := sum_eq_single (s:=N.primeFactors) (f:=fun p => (sigma 1 (p^N.factorization p)).factorization 11) 3 (by
    intro p pm p3
    apply Nat.factorization_eq_zero_of_not_dvd
    by_cases p5 : p=5
    · subst p
      rw [five,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      decide
    by_cases p11 : p=11
    · subst p
      exact no_self_eleven _
    by_cases high : 4≤N.factorization p
    · exact none p pm p3 p5 p11 high
    have ev := Nat.even_iff.mp (even_away_five ho hN five p5)
    have hp := Nat.prime_of_mem_primeFactors pm
    have pos := hp.factorization_pos_of_dvd hN.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    rw [show N.factorization p=2 by omega]
    exact two_mod_three_not_dvd_square_sigma eleven_prime (by decide) hp) (by
      intro hm
      exact (hm (Finsupp.mem_support_iff.mpr (by change N.factorization 3≠0; omega))).elim)
  rw [eq] at total
  omega

/-- Every odd perfect multiple of 165 has at least three distinct prime fourth powers. -/
theorem one_sixty_five_three_fourth_powers {N : ℕ} (ho : Odd N) (hN : N.Perfect) (hd : 165∣N) :
    3≤(N.primeFactors.filter fun p => 4≤N.factorization p).card := by
  obtain ⟨_,three,eleven⟩ := one_sixty_five_exponents ho hN hd
  obtain ⟨p,pm,p3,_,p11,high,_⟩ := one_sixty_five_external_supplier ho hN hd
  have mem {q : ℕ} (hq : 4≤N.factorization q) :
      q∈(N.primeFactors.filter fun t => 4≤N.factorization t) :=
    mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by change N.factorization q≠0; omega),hq⟩
  have sub : ({3,11,p}:Finset ℕ)⊆N.primeFactors.filter (fun t => 4≤N.factorization t) :=
    insert_subset (mem three) (insert_subset (mem eleven) (singleton_subset_iff.mpr (mem high)))
  simpa [Ne.symm p3, Ne.symm p11] using card_le_card sub

/-- Whenever five divides the length at three and N itself, 11 is forced
and the fourth-power count applies for the entire family of lengths. -/
theorem five_dividing_three_length_three_fourth_powers {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : 5∣N) (hlen : 5∣N.factorization 3+1) :
    3≤(N.primeFactors.filter fun p => 4≤N.factorization p).card := by
  have eleven := length_target (k:=4) hN Nat.prime_three eleven_prime (by decide)
    (by decide) hlen
  have three := (Nat.prime_three.dvd_iff_one_le_factorization hN.2.ne').mpr (by omega)
  exact one_sixty_five_three_fourth_powers ho hN
    ((by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd three h5)
      (Nat.dvd_of_mem_primeFactors eleven))

end OddPerfect.FiveThirds
