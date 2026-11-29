module

public import OddPerfect.FiveThirdsElevenJointSupply

/-!
# Bounds on square components at a prescribed rational abundancy

BRANCH_MAP: ROOT.
Closure: Bound the number of missing square components from S alone, turning the
fixed-S search for an odd perfect number into a finite decision without a size bound.

In fact any positive balance b·σ(U) = a·U bounds the size of the prime
support of U when all its prime exponents are two. Its primes two modulo
three divide b. The primes one modulo three each contribute one factor of
three to σ(U).
-/

public section

namespace OddPerfect.SquareTail

open ArithmeticFunction Finset

/-- Every prime of the square tail congruent to two modulo three divides the
denominator in any positive integral representation of its target index. -/
theorem two_mod_three_mem_denominator {a b U p : ℕ} (hb : 0<b) (hU : 0<U)
    (h : b*sigma 1 U=a*U) (hSq : ∀ q∈U.primeFactors, U.factorization q=2)
    (hp : p∈U.primeFactors) (hp2 : p%3=2) : p∈b.primeFactors := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have noU : ¬p ∣ sigma 1 U := by
    intro hd
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hU.ne'] at hd
    obtain ⟨q,hq,hcomp⟩ := (prime.prime.dvd_finsetProd_iff _).mp hd
    rw [hSq q hq] at hcomp
    exact FiveThirds.two_mod_three_not_dvd_square_sigma prime hp2
      (Nat.prime_of_mem_primeFactors hq) hcomp
  have hd := (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left U a)
  rw [←h] at hd
  exact Nat.mem_primeFactors.mpr ⟨prime,(prime.dvd_mul.mp hd).resolve_right noU,hb.ne'⟩

/-- Each square component one modulo three contributes at least one factor
of three to the divisor sum, independently of any prescribed index. -/
theorem one_mod_three_card_le_sigma {U : ℕ} (hU : 0<U)
    (hSq : ∀ p∈U.primeFactors, U.factorization p=2) :
    (U.primeFactors.filter fun p => p%3=1).card ≤ (sigma 1 U).factorization 3 := by
  let T := U.primeFactors.filter fun p => p%3=1
  let w (p : ℕ) := (sigma 1 (p^U.factorization p)).factorization 3
  have hpos {p : ℕ} (hm : p∈U.primeFactors) : 0<sigma 1 (p^U.factorization p) :=
    sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hm).ne_zero)
  have one_le {p : ℕ} (hm : p∈T) : 1≤w p := by
    obtain ⟨hp,hr⟩ := mem_filter.mp hm
    apply (Nat.prime_three.dvd_iff_one_le_factorization (hpos hp).ne').mp
    rw [hSq p hp,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one]
    have hc : p ≡ 1 [MOD 3] := hr
    exact Nat.dvd_of_mod_eq_zero (((Nat.ModEq.refl 1).add hc).add (hc.pow 2))
  calc
    T.card = ∑ _p∈T,(1:ℕ) := by simp
    _ ≤ ∑ p∈T,w p := sum_le_sum fun _ hp => one_le hp
    _ ≤ ∑ p∈U.primeFactors,w p := sum_le_sum_of_subset (filter_subset _ _)
    _ = (sigma 1 U).factorization 3 := by
      rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hU.ne']
      exact (Nat.factorization_prod_apply (fun p hp => (hpos hp).ne')).symm

private theorem sigma_three_le_of_balance {a b U : ℕ} (ha : 0<a) (hb : 0<b) (hU : 0<U)
    (h : b*sigma 1 U=a*U) : (sigma 1 U).factorization 3 ≤ a.factorization 3+U.factorization 3 := by
  have hv := congrArg (fun n : ℕ => n.factorization 3) h
  change (b*sigma 1 U).factorization 3=(a*U).factorization 3 at hv
  rw [Nat.factorization_mul hb.ne' (sigma_pos 1 _ hU.ne').ne', Nat.factorization_mul ha.ne' hU.ne',
    Finsupp.add_apply,Finsupp.add_apply] at hv
  omega

/-- Count only the relevant denominator primes and charge the component at
three only if it occurs in the square tail. -/
theorem primeFactors_card_le_by_residue_of_balance {a b U : ℕ} (ha : 0<a) (hb : 0<b)
    (hU : 0<U) (h : b*sigma 1 U=a*U) (hSq : ∀ p∈U.primeFactors, U.factorization p=2) :
    U.primeFactors.card ≤ (b.primeFactors.filter fun p => p%3=2).card +
      (a.factorization 3+U.factorization 3) + (if 3 ∣ U then 1 else 0) := by
  let A := b.primeFactors.filter fun p => p%3=2
  let B := U.primeFactors.filter fun p => p%3=1
  have hB : B.card ≤ a.factorization 3+U.factorization 3 :=
    (one_mod_three_card_le_sigma hU hSq).trans (sigma_three_le_of_balance ha hb hU h)
  have covers {p : ℕ} (hp : p∈U.primeFactors) : p=3 ∨ p∈A∪B := by
    by_cases h3 : p=3
    · exact Or.inl h3
    right
    have prime := Nat.prime_of_mem_primeFactors hp
    have hn : ¬3 ∣ p := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp hd).symm
    by_cases h1 : p%3=1
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp,h1⟩))
    have h2 : p%3=2 := by omega
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨two_mod_three_mem_denominator hb hU h hSq hp h2,h2⟩))
  change U.primeFactors.card ≤ A.card + (a.factorization 3+U.factorization 3) + _
  have hab := card_union_le A B
  by_cases h3 : 3 ∣ U
  · rw [ite_eq_left h3]
    have sub : U.primeFactors ⊆ insert 3 (A∪B) := fun _ hp => mem_insert.mpr (covers hp)
    have hcard := (card_le_card sub).trans (card_insert_le 3 (A∪B))
    omega
  · rw [ite_eq_right h3]
    have sub : U.primeFactors ⊆ A∪B := by
      intro p hp
      exact (covers hp).resolve_left (fun eq => h3 (eq ▸ Nat.dvd_of_mem_primeFactors hp))
    have hcard := card_le_card sub
    omega

/-- A finite bound depending only on the two supplied positive integers
representing the index. They need not be coprime. -/
theorem primeFactors_card_le_of_balance {a b U : ℕ} (ha : 0<a) (hb : 0<b) (hU : 0<U)
    (h : b*sigma 1 U=a*U) (hSq : ∀ p∈U.primeFactors, U.factorization p=2) :
    U.primeFactors.card ≤ b.primeFactors.card + a.factorization 3 + 3 := by
  have hbound := primeFactors_card_le_by_residue_of_balance ha hb hU h hSq
  have hsub := card_le_card (filter_subset (fun p : ℕ => p%3=2) b.primeFactors)
  by_cases h3 : 3 ∣ U
  · rw [ite_eq_left h3,hSq 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hU.ne'⟩)] at hbound
    omega
  · rw [ite_eq_right h3,Nat.factorization_eq_zero_of_not_dvd h3] at hbound
    omega

private theorem perfect_balance {S U : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hN : (S*U).Perfect) : sigma 1 S*sigma 1 U=(2*S)*U := by
  rw [←isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply,Nat.mul_assoc]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos hS hU)).mp hN

/-- A ceiling depending only on S. If three occurs in U, it has exponent two
and contributes one prime itself; coprimality then removes it from S. -/
theorem primeFactors_card_le_max {S U : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hN : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2) :
    U.primeFactors.card ≤ ((sigma 1 S).primeFactors.filter fun p => p%3=2).card +
      max (S.factorization 3) 3 := by
  have hbound := primeFactors_card_le_by_residue_of_balance (Nat.mul_pos (by decide : 0<2) hS)
    (sigma_pos 1 _ hS.ne') hU (perfect_balance hS hU hc hN) hSq
  have htwo : (2*S).factorization 3 = S.factorization 3 := by
    rw [Nat.factorization_mul (by decide) hS.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),zero_add]
  rw [htwo] at hbound
  by_cases h3 : 3 ∣ U
  · have eU := hSq 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hU.ne'⟩)
    have eS := Nat.factorization_eq_zero_of_not_dvd
      (Nat.prime_three.coprime_iff_not_dvd.mp (hc.coprime_dvd_right h3).symm)
    rw [ite_eq_left h3,eU,eS] at hbound
    rw [eS]
    omega
  · rw [ite_eq_right h3,Nat.factorization_eq_zero_of_not_dvd h3] at hbound
    omega

/-- Uniform finite fuel for a search from the specified part alone. -/
theorem primeFactors_card_le {S U : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hN : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2) :
    U.primeFactors.card ≤ (sigma 1 S).primeFactors.card + S.factorization 3 + 3 := by
  have hbound := primeFactors_card_le_max hS hU hc hN hSq
  have hsub := card_le_card (filter_subset (fun p : ℕ => p%3=2) (sigma 1 S).primeFactors)
  omega

end OddPerfect.SquareTail
