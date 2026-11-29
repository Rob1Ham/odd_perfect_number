module

public import OddPerfect.PerfectSquareInert
public import Mathlib.Data.Finset.Sort

/-!
# Completing a specified part with one missing inert prime power and a square tail

BRANCH_MAP: ROOT. A missing odd prime two modulo three receives no supply
from its own component or from a tail of distinct prime squares. Its full
power is recoverable from the divisor sum of the supplied part.
-/

public section

namespace OddPerfect.SquareTail

open ArithmeticFunction Finset

/-- The specified part alone gives the exact exponent of a missing odd prime
two modulo three. The perfect product itself need not be assumed odd here. -/
theorem missing_inert_exponent {A h e U : ℕ} (hA : 0<A) (hU : 0<U)
    (hh : h.Prime) (ho : Odd h) (h3 : h%3=2) (hout : ¬h∣A) (he : 0<e)
    (hc : (A*h^e).Coprime U) (hp : (A*h^e*U).Perfect)
    (hs : ∀ p∈U.primeFactors, U.factorization p=2) :
    e=(sigma 1 A).factorization h ∧ h∈(sigma 1 A).primeFactors := by
  have hq := pow_pos hh.pos e
  have hd : h ∣ A*h^e := (dvd_pow_self h he.ne').trans (dvd_mul_left _ _)
  have hnoU := hh.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hd)
  have hcop : A.Coprime (h^e) := (hh.coprime_iff_not_dvd.mpr hout).symm.pow_right e
  have hno : ¬h ∣ sigma 1 (h^e) := by
    rw [sigma_one_apply_prime_pow hh, geom_sum_succ]
    exact fun d => hh.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr d)
  have hv := inert_sigma_valuation (Nat.mul_pos hA hq) hU hc hp hs hh ho h3
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.factorization_mul
    (sigma_pos 1 _ hA.ne').ne' (sigma_pos 1 _ hq.ne').ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hno, add_zero,
    Nat.factorization_mul hA.ne' hq.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hout, Nat.factorization_pow_self hh,
    zero_add, Nat.factorization_eq_zero_of_not_dvd hnoU, add_zero] at hv
  refine ⟨hv.symm,?_⟩
  change h∈(sigma 1 A).factorization.support
  exact Finsupp.mem_support_iff.mpr (by rw [hv]; omega)

/-- Completed products obtained by adjoining one missing odd prime two modulo
three to A before invoking the square-tail solver. An output with several
such descriptions appears once. -/
@[expose] def missingInertPerfectCompletions (A : ℕ) : List ℕ :=
  let z := squarePrefixSigma A
  (((threeFreeTailPrimes A).sort (·≤·)).filterMap fun h =>
    let S := A*h^(z.factorization h)
    (oddPerfectSquareCompletion S).map (S*·)).eraseDups

/-- The finite list contains exactly the odd perfect products with such a
missing component. Neither its size nor the square tail's size is bounded. -/
theorem mem_missingInertPerfectCompletions {A N : ℕ} (hA : 1<A) :
    N∈missingInertPerfectCompletions A ↔
      ∃ h e U : ℕ, h.Prime ∧ Odd h ∧ h%3=2 ∧ ¬h∣A ∧ 0<e ∧ 0<U ∧
        (A*h^e).Coprime U ∧ (∀ p∈U.primeFactors, U.factorization p=2) ∧
        Odd N ∧ N.Perfect ∧ A*h^e*U=N := by
  have hA0 : 0<A := by omega
  simp only [missingInertPerfectCompletions, List.mem_eraseDups, List.mem_filterMap,
    Finset.mem_sort, Option.map_eq_some_iff, threeFreeTailPrimes, squarePrefixSigma_eq hA0,mem_filter]
  constructor
  · rintro ⟨h,⟨hm,h3,hout⟩,U,hret,hprod⟩
    have hp := Nat.prime_of_mem_primeFactors hm
    have ho := hp.odd_of_ne_two (fun eq => hout (eq ▸ dvd_mul_right 2 A))
    have hn : ¬h∣A := fun hd => hout (hd.trans (dvd_mul_left A 2))
    let e := (sigma 1 A).factorization h
    have he : 0<e := hp.factorization_pos_of_dvd (sigma_pos 1 _ hA0.ne').ne'
      (Nat.dvd_of_mem_primeFactors hm)
    have hS : 1<A*h^e := hA.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hp.pos e))
    obtain ⟨hU,hc,hs,hoN,hN⟩ := (oddPerfectSquareCompletion_eq_some_iff hS).mp hret
    exact ⟨h,e,U,hp,ho,h3,hn,he,hU,hc,hs,hprod ▸ hoN,hprod ▸ hN,hprod⟩
  · rintro ⟨h,e,U,hp,ho,h3,hout,he,hU,hc,hs,hoN,hN,rfl⟩
    obtain ⟨rfl,hm⟩ := missing_inert_exponent hA0 hU hp ho h3 hout he hc hN hs
    have hn2 : ¬h∣2 := fun hd =>
      ho.not_two_dvd_nat (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd) ▸ dvd_rfl)
    have hn : ¬h∣2*A := fun hd => (hp.dvd_mul.mp hd).elim hn2 hout
    have hS := hA.trans_le (Nat.le_mul_of_pos_right A (pow_pos hp.pos ((sigma 1 A).factorization h)))
    exact ⟨h,⟨hm,h3,hn⟩,U,(oddPerfectSquareCompletion_eq_some_iff hS).mpr
      ⟨hU,hc,hs,hoN,hN⟩,rfl⟩

/-- A nonempty result decides existence within the entire one-missing-prime family. -/
theorem missingInertPerfectCompletions_nonempty_iff {A : ℕ} (hA : 1<A) :
    missingInertPerfectCompletions A≠[] ↔
      ∃ h e U : ℕ, h.Prime ∧ Odd h ∧ h%3=2 ∧ ¬h∣A ∧ 0<e ∧ 0<U ∧
        (A*h^e).Coprime U ∧ (∀ p∈U.primeFactors, U.factorization p=2) ∧
        Odd (A*h^e*U) ∧ (A*h^e*U).Perfect := by
  constructor
  · intro hn
    obtain ⟨N,hm⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨h,e,U,hp,ho,h3,hn,he,hU,hc,hs,hoN,hN,rfl⟩ := (mem_missingInertPerfectCompletions hA).mp hm
    exact ⟨h,e,U,hp,ho,h3,hn,he,hU,hc,hs,hoN,hN⟩
  · rintro ⟨h,e,U,hp,ho,h3,hn,he,hU,hc,hs,hoN,hN⟩ heq
    have hm := (mem_missingInertPerfectCompletions hA).mpr
      ⟨h,e,U,hp,ho,h3,hn,he,hU,hc,hs,hoN,hN,rfl⟩
    simp [heq] at hm

end OddPerfect.SquareTail
