module

public import OddPerfect.FiveThirdsCofactor
public import OddPerfect.CyclotomicOrders
public import OddPerfect.FermatEuler
import all OddPerfect.FermatEuler

/-!
# The 3-adic budget for arbitrary residue-prime support

BRANCH_MAP: A1. Closure: exclude candidates whenever an actual component
requires more distinct multiplicative orders divisible by three than there
are available target primes in the residue class one modulo three.

Nielsen, *Odd perfect numbers have at least nine distinct prime factors*,
Lemmas 4–5 give the primitive-order and Fermat-prime valuation facts behind
this specialization. At most three residue primes, Chein's lemma in Hagis,
Proposition 6.6, gives a sharper bound on the exponent at three.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- The primes of a candidate cofactor which are one modulo three. -/
abbrev residueThreeSupport (d : ℕ) : Finset ℕ := d.primeFactors.filter (fun p => p%3 = 1)

private theorem support_eq {d : ℕ} (hd : 0 < d) : oneModSupport (5*d) 3 = residueThreeSupport d := by
  ext q
  constructor
  · intro hq
    obtain ⟨hqN, hpred⟩ := mem_filter.mp hq
    obtain ⟨hq, hdvd, _⟩ := Nat.mem_primeFactors.mp hqN
    have hq3 : q%3 = 1 := by have := hq.one_lt; omega
    have hqd := (hq.dvd_mul.mp hdvd).resolve_left (fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h
      omega)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqd, hd.ne'⟩, hq3⟩
  · intro hm
    obtain ⟨hq, hq3⟩ := mem_filter.mp hm
    have hp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hqd _, by positivity⟩,
      by have := hp.one_lt; omega⟩

private theorem exponent_in_perfect {d p : ℕ} (hd : 0 < d) (h5 : ¬5 ∣ d)
    (hp : p ∈ d.primeFactors) : (5*d).factorization p = d.factorization p := by
  have hnd : ¬p ∣ 5 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (by decide : Nat.Prime 5)).mp h
    exact h5 (this ▸ Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.factorization_mul (by decide) hd.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]

/-- Each divisor of a prime-power length that is a multiple of three
needs a different target in the residue class, and the source cannot count
itself. This includes mixed orders such as 15 and 21. -/
theorem count_three_divisible_orders {d p : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hp : p ∈ d.primeFactors) :
    (((d.factorization p+1).divisors.filter (fun t => 3 ∣ t)).card) ≤
      ((residueThreeSupport d).erase p).card := by
  classical
  obtain ⟨ho, hperf, h5⟩ := (FiveThirdsCofactor.weiner_iff hd).mp h
  have he := exponent_in_perfect hd h5 hp
  let S := ((d.factorization p+1).divisors.filter (fun t => 3 ∣ t))
  let T := (residueThreeSupport d).erase p
  have hsub : S ⊆ T.image (fun r => orderOf (p : ZMod r)) := by
    intro t ht
    obtain ⟨htd, ht3⟩ := mem_filter.mp ht
    have htpos := Nat.pos_of_mem_divisors htd
    have htlen := Nat.dvd_of_mem_divisors htd
    obtain ⟨r, hr, hor, hpred⟩ := exists_forced_order_of_length hperf ho
      (Nat.prime_of_mem_primeFactors hp) he (by omega : 1<t) htlen
    obtain ⟨hrp, hrN⟩ := mem_erase.mp hr
    have hm : r ∈ oneModSupport (5*d) 3 := mem_filter.mpr ⟨hrN, ht3.trans hpred⟩
    rw [support_eq hd] at hm
    exact mem_image.mpr ⟨r, mem_erase.mpr ⟨hrp,hm⟩,hor⟩
  exact (card_le_card hsub).trans card_image_le

private theorem nonsource {p e : ℕ} (hp : p.Prime) (he : Even e) (hm : p%3 ≠ 1) :
    (sigma 1 (p^e)).factorization 3 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  by_cases hc : p=3
  · subst p
    have hsig := sigma_prime_pow_mod_self Nat.prime_three e
    rw [Nat.mod_eq_zero_of_dvd hd] at hsig
    contradiction
  · have hzero : (p : ZMod 3) ≠ 0 := by
      intro hz
      exact hc ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp ((ZMod.natCast_eq_zero_iff p 3).mp hz)).symm
    obtain ⟨t, ht⟩ := isSquare_of_dvd_sigma_even hp Nat.prime_three he hd
    have hs := (by decide : ∀ r : ZMod 3, r*r = 0 ∨ r*r = 1) t
    have h1 : (p : ZMod 3) = 1 := (ht ▸ hs).resolve_left hzero
    exact hm ((ZMod.natCast_eq_natCast_iff p 1 3).mp (by simpa using h1))

/-- All copies of three beyond the one contributed by the Euler component
are accounted for exactly by lengths at the residue-one primes. -/
theorem three_exponent_eq_length_sum {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d) :
    d.factorization 3 = 1 + ∑ p ∈ residueThreeSupport d, (d.factorization p+1).factorization 3 := by
  obtain ⟨_, hsq, _⟩ := FiveThirdsCofactor.witness_shape hd h
  have hv := congrArg (fun n : ℕ => n.factorization 3) h
  change (3*sigma 1 d).factorization 3 = (5*d).factorization 3 at hv
  rw [Nat.factorization_mul (by decide) (sigma_pos 1 _ hd.ne').ne', Finsupp.add_apply,
    Nat.prime_three.factorization_self, Nat.factorization_mul (by decide) hd.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 5), zero_add] at hv
  rw [← hv]
  congr 1
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hd.ne']
  change (∏ p ∈ d.primeFactors, sigma 1 (p^d.factorization p)).factorization 3 = _
  rw [Nat.factorization_prod_apply (fun p hp => (sigma_pos 1 _
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'), residueThreeSupport, sum_filter]
  apply sum_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  split_ifs with hp3
  · exact sigma_factorization_of_dvd_pred Nat.prime_three (by decide) hprime (by omega)
  · exact nonsource hprime (Nat.isSquare_iff_even_factorization.mp hsq p hprime) hp3

/-- The total demand at three, except for the one copy from the Euler
component, cannot exceed the number of actual directed divisor-sum edges
between the primes one modulo three. -/
theorem three_exponent_le_edges {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d) :
    d.factorization 3 ≤ 1 + (inducedSigmaEdges (5*d) (residueThreeSupport d)).card := by
  classical
  obtain ⟨_, hperf, h5⟩ := (FiveThirdsCofactor.weiner_iff hd).mp h
  let C := residueThreeSupport d
  let E := inducedSigmaEdges (5*d) C
  have hsub : C ⊆ (5*d).primeFactors := by
    intro p hp
    change p ∈ residueThreeSupport d at hp
    rw [← support_eq hd] at hp
    exact (mem_filter.mp hp).1
  have hrow (p : ℕ) (hp : p ∈ C) :
      (d.factorization p+1).factorization 3 ≤ (E.filter (fun z => z.1=p)).card := by
    have hv := length_valuation_le_oneModEdges hperf Nat.prime_three (by decide) (hsub hp)
    rw [exponent_in_perfect hd h5 (mem_filter.mp hp).1] at hv
    rw [support_eq hd] at hv
    apply hv.trans
    apply card_le_card_of_injOn (fun r : ℕ => (p,r))
    · intro r hr
      obtain ⟨hrm, hdiv⟩ := mem_filter.mp hr
      obtain ⟨hrp, hrs⟩ := mem_erase.mp hrm
      rw [← exponent_in_perfect hd h5 (mem_filter.mp hp).1] at hdiv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp,hrs,hrp.symm⟩,
        hsub hp,hsub hrs,hdiv⟩,rfl⟩
    · intro i _ j _ heq
      exact (Prod.mk.inj heq).2
  have hcover : E.filter (fun z => z.1 ∈ C) = E := filter_eq_self.mpr
    (fun _ hm => (mem_offDiag.mp (mem_filter.mp hm).1).1)
  rw [three_exponent_eq_length_sum hd h]
  apply Nat.add_le_add_left
  exact (sum_le_sum hrow).trans_eq ((sum_card_fiberwise_eq_card_filter E C Prod.fst).trans (congrArg card hcover))

/-- Quadratic reciprocity sharpens the bound by the number of unordered pairs
whose members are also three modulo four. -/
theorem three_exponent_support_bound {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d) :
    let C := residueThreeSupport d
    let t := (C.filter (fun p => p%4=3)).card
    2*(d.factorization 3 - 1) + t*(t-1) ≤ 2*(C.card*(C.card-1)) := by
  dsimp only
  obtain ⟨ho,hperf,_⟩ := (FiveThirdsCofactor.weiner_iff hd).mp h
  have hedges := three_exponent_le_edges hd h
  have hc := two_induced_edges_add_three_pairs_le hperf ho (residueThreeSupport d)
  omega

/-- Since the exponent at three is even, the unrefined edge bound rounds
 down to k(k−1), where k counts only primes one modulo three. -/
theorem three_exponent_le_support_pairs {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d) :
    let k := (residueThreeSupport d).card
    d.factorization 3 ≤ k*(k-1) := by
  dsimp only
  have hmax := three_exponent_support_bound hd h
  dsimp only at hmax
  obtain ⟨_, hs, _⟩ := FiveThirdsCofactor.witness_shape hd h
  have he := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hs 3 Nat.prime_three)
  have hk := Nat.even_iff.mp (Nat.even_mul_pred_self (residueThreeSupport d).card)
  omega

end OddPerfect.FiveThirds
