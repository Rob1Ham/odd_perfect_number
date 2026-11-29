module

public import OddPerfect.FiveThirdsSparseShape
public import OddPerfect.FiveThirdsTwoPrimes
import all OddPerfect.FiveThirdsSparseShape
import all OddPerfect.FiveThirdsSixtyOneFourLarge
import all OddPerfect.FiveThirdsTwoPrimes
import OddPerfect.FiveThirdsCofactor

/-!
# The two high primes when the 13 exponent exceeds two

BRANCH_MAP: ROOT. Closure argument: rule out every odd perfect number with exact 5
and 3² and fewer than three distinct prime fourth powers, without a condition
on the exponent at 13. This module isolates the only possible split primes
and forces an edge from the unique split square to the supplier of five.
-/

public section

namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- All prime divisors one modulo three, both high primes and the necessary
divisibility from the unique split square to the supplier of five. -/
structure HigherThirteenSplit (N p r : ℕ) : Prop where
  odd : Odd N
  perfect : N.Perfect
  h5 : N.factorization 5=1
  h3 : N.factorization 3=2
  h13 : 4≤N.factorization 13
  pPrime : p.Prime
  rPrime : r.Prime
  p15 : p%15=1
  r3 : r%3=1
  r13 : r≠13
  rp : r≠p
  pLen : 5∣N.factorization p+1
  rSquare : N.factorization r=2
  highs : (N.primeFactors.filter fun q => 4≤N.factorization q)={13,p}
  splits : (N.primeFactors.filter fun q => q%3=1)={13,p,r}
  p13 : p≠13
  pG : p∣r^2+r+1

private theorem three_split_primes {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h13 : 4≤N.factorization 13) :
    3≤(N.primeFactors.filter fun q => q%3=1).card := by
  let d := ordCompl[5] N
  have hd : 0<d := Nat.ordCompl_pos 5 hN.2.ne'
  have ne : ¬5∣d := Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) hN.2.ne'
  have eq : 5*d=N := by
    have he := Nat.ordProj_mul_ordCompl_eq_self N 5
    change 5^N.factorization 5*d=N at he
    simpa only [h5,pow_one] using he
  have bal := (FiveThirdsCofactor.weiner_iff hd).mpr ⟨eq ▸ ho,eq ▸ hN,ne⟩
  obtain ⟨hdo,hds,_⟩ := FiveThirdsCofactor.witness_shape hd bal
  by_contra! few
  have sub : (d.primeFactors.filter fun q => q%3=1)⊆(N.primeFactors.filter fun q => q%3=1) := by
    intro q h
    obtain ⟨hm,hr⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.ordCompl_dvd N 5) hN.2.ne' hm,hr⟩
  have v := (five_thirds_two_prime_components hdo hds bal (by have := card_le_card sub; omega)).2.1
  change (ordCompl[5] N).factorization 13=2 at v
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne (by decide : (13:ℕ)≠5)] at v
  omega

private theorem split_square_unique {N r q : ℕ} (hN : N.Perfect) (h5 : N.factorization 5=1)
    (h3 : N.factorization 3=2)
    (rm : r∈N.primeFactors) (re : N.factorization r=2) (rr : r%3=1)
    (qm : q∈N.primeFactors) (qe : N.factorization q=2) (qr : q%3=1) : q=r := by
  by_contra hne
  have m5 : 5∈N.primeFactors := Finsupp.mem_support_iff.mpr (by change N.factorization 5≠0; omega)
  have src {x : ℕ} (hm : x∈N.primeFactors) (he : N.factorization x=2) (hr : x%3=1) :
      3∣sigma 1 (x^N.factorization x) := by
    rw [he,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hm)]
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one]
    have hc : x ≡ 1 [MOD 3] := hr
    exact Nat.dvd_of_mod_eq_zero (((Nat.ModEq.refl 1).add hc).add (hc.pow 2))
  have sub : ({5,q,r}:Finset ℕ)⊆N.primeFactors := by simp [insert_subset_iff,m5,qm,rm]
  have num := card_le_factorization_of_sigma_sources hN (by decide : Odd 3) Nat.prime_three {5,q,r} sub (by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · rw [h5,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      decide
    · exact src qm qe qr
    · exact src rm re rr)
  have card : ({5,q,r}:Finset ℕ).card=3 := by simp [hne,show 5≠q by omega,show 5≠r by omega]
  omega

private theorem supplier {N : ℕ} (ho : Odd N) (hN : N.Perfect) (h5 : N.factorization 5=1) :
    ∃ p∈N.primeFactors, p%5=1 ∧ 5∣N.factorization p+1 ∧ 4≤N.factorization p := by
  have p5 : Nat.Prime 5 := by decide
  have m5 : 5∈N.primeFactors := Finsupp.mem_support_iff.mpr (by change N.factorization 5≠0; omega)
  have hd : 5∣sigma 1 N := by
    rw [sigma_one_apply,(Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN]
    exact (Nat.dvd_of_mem_primeFactors m5).trans (dvd_mul_left _ 2)
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hN.2.ne'] at hd
  obtain ⟨p,hm,hcomp⟩ := (p5.prime.dvd_finsetProd_iff _).mp hd
  have hp := Nat.prime_of_mem_primeFactors hm
  have ne5 : p≠5 := by
    rintro rfl
    change 5∣sigma 1 (5^N.factorization 5) at hcomp
    rw [h5,sigma_one_apply_prime_pow p5] at hcomp
    exact (by decide : ¬5∣∑ j∈range (1+1),(5:ℕ)^j) hcomp
  obtain ⟨hmod,hlen⟩ := supply_five_length hp ne5 (even_away_five ho hN h5 ne5) hcomp
  exact ⟨p,hm,hmod,hlen,by omega⟩

private theorem supplier_dvd_square_output {N p r : ℕ} (hN : N.Perfect) (rp : r.Prime)
    (r3 : r%3=1) (re : N.factorization r=2)
    (splits : (N.primeFactors.filter fun q => q%3=1)={13,p,r}) : p∣r^2+r+1 := by
  by_contra no
  have hG : 3 ∣ r^2+r+1 := by
    have hc : r ≡ 1 [MOD 3] := r3
    exact Nat.dvd_of_mod_eq_zero (((hc.pow 2).add hc).add (Nat.ModEq.refl 1))
  have hgeom : ∑ i∈range 3,r^i = r^2+r+1 := by simp [sum_range_succ]; omega
  have hnine := not_sq_dvd_geom_sum Nat.prime_three (by decide) (hgeom ▸ hG)
  rw [hgeom] at hnine
  obtain ⟨u,hu⟩ := hG
  have not3 : ¬3∣u := fun h => hnine (by rw [hu,pow_two]; exact Nat.mul_dvd_mul_left 3 h)
  have hu0 : u≠0 := by omega
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p:=13) hu0 (fun {q} hq hqu => by
    have q3 : q≠3 := fun eq => not3 (eq ▸ hqu)
    have qG : q∣r^2+r+1 := hu ▸ dvd_mul_of_dvd_right hqu 3
    have ⟨qq,neq⟩ := residue_of_dvd_geom rp hq q3 (by rwa [sigma_square_eq rp])
    have qm := target hN rp re hq (hq.odd_of_ne_two (by omega)) (hgeom ▸ qG)
    have mem : q∈({13,p,r}:Finset ℕ) := splits ▸ mem_filter.mpr ⟨qm,qq⟩
    simp only [mem_insert,mem_singleton] at mem
    exact mem.resolve_right (fun h => h.elim (fun eq => no (eq ▸ qG)) neq))
  exact five_thirds_nagell_thirteen r _ rp (hu.trans (congrArg (3*·) hpow))

/-- The complete high and split support forced under the proposed two-prime bound. -/
theorem exists_higher_thirteen_split {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : 4≤N.factorization 13)
    (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) :
    ∃ p r, HigherThirteenSplit N p r := by
  let H := N.primeFactors.filter fun q => 4≤N.factorization q
  let S := N.primeFactors.filter fun q => q%3=1
  have m13 : 13∈N.primeFactors := Finsupp.mem_support_iff.mpr (by change N.factorization 13≠0; omega)
  obtain ⟨p,pm,p5,plen,pe⟩ := supplier ho hN h5
  have ne : p≠13 := by omega
  have subH : ({13,p}:Finset ℕ)⊆H := insert_subset (mem_filter.mpr ⟨m13,h13⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨pm,pe⟩))
  have highs : H={13,p} := (eq_of_subset_of_card_le subH (by simpa [ne.symm] using cap)).symm
  have cS : 3≤S.card := three_split_primes ho hN h5 h13
  have square {q : ℕ} (qm : q∈N.primeFactors) (q5 : q≠5) (q13 : q≠13) (qp : q≠p) :
      N.factorization q=2 := by
    have low : ¬4≤N.factorization q := by
      intro high
      have h : q∈H := mem_filter.mpr ⟨qm,high⟩
      simp [highs,q13,qp] at h
    have ev := Nat.even_iff.mp (even_away_five ho hN h5 q5)
    have pos := (Nat.prime_of_mem_primeFactors qm).factorization_pos_of_dvd hN.2.ne' (Nat.dvd_of_mem_primeFactors qm)
    omega
  have nsub : ¬S⊆{13,p} := fun h => by
    have c := card_le_card h
    simp [ne.symm] at c
    omega
  obtain ⟨r,rs,other⟩ := not_subset.mp nsub
  obtain ⟨rm,r3⟩ := mem_filter.mp rs
  simp only [mem_insert,mem_singleton,not_or] at other
  have rSq := square rm (by omega) other.1 other.2
  have upper : S⊆{13,p,r} := by
    intro q qs
    obtain ⟨qm,q3⟩ := mem_filter.mp qs
    simp only [mem_insert,mem_singleton]
    by_cases q13 : q=13
    · exact Or.inl q13
    by_cases qp : q=p
    · exact Or.inr (Or.inl qp)
    exact Or.inr (Or.inr (split_square_unique hN h5 h3 rm rSq r3 qm (square qm (by omega) q13 qp) q3))
  have eqS := (eq_of_subset_of_card_le upper (by
    simpa [ne.symm,Ne.symm other.1,Ne.symm other.2] using cS))
  have pmS : p∈S := eqS ▸ (by simp)
  have p3 := (mem_filter.mp pmS).2
  exact ⟨p,r,ho,hN,h5,h3,h13,Nat.prime_of_mem_primeFactors pm,Nat.prime_of_mem_primeFactors rm,
    by omega,r3,other.1,other.2,plen,rSq,highs,eqS,ne,
    supplier_dvd_square_output hN (Nat.prime_of_mem_primeFactors rm) r3 rSq eqS⟩

end OddPerfect.FiveThirds
