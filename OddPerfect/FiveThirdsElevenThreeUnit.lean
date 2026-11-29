module

public import OddPerfect.FiveThirdsElevenPrefix
import all OddPerfect.FiveThirdsSixtyOneLengths
import Mathlib.Tactic.IntervalCases

/-!
# A large exponent at a prime one modulo three in the 3⁴·11⁴ branch

BRANCH_MAP: ROOT (five-thirds).
Closure: The balance fixes the divisor sum modulo 81. If each residual prime
one modulo three occurs to exponent two, every component, and hence the full
product, is a power of three times an integer one modulo three. This contradicts
the fixed residue and excludes that exponent family at arbitrary support size.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- A positive cofactor of index 3267/3221 has divisor sum 54 modulo 81. -/
theorem eleven_sigma_mod_eighty_one {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t) :
    sigma 1 t % 81 = 54 := by
  obtain ⟨_,sq,_,_,floor⟩ := eleven_cofactor_shape ht h
  have hnd : ¬3 ∣ t := fun hd => (by decide : ¬73≤3) (floor 3 Nat.prime_three hd)
  have hres : t%3=1 := by
    obtain ⟨a,ha⟩ := sq
    have hmod := Nat.mul_mod a a 3
    rw [←ha] at hmod
    have hr : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
    clear h
    rcases hr with hr|hr|hr <;> rw [hr] at hmod <;> omega
  have hinv : 17*3221 ≡ 1 [MOD 81] := by decide
  have hcoeff : 17*3267 ≡ 54 [MOD 81] := by decide
  have h27 := Nat.ModEq.mul_left' 27 (show t ≡ 1 [MOD 3] from hres)
  have h54 : 54*t ≡ 54 [MOD 81] := by
    simpa only [←Nat.mul_assoc, Nat.mul_one] using h27.mul_left 2
  have hout : sigma 1 t ≡ 54 [MOD 81] := calc
    _ ≡ (17*3221)*sigma 1 t [MOD 81] := by
      simpa only [one_mul] using (hinv.mul_right (sigma 1 t)).symm
    _ = (17*3267)*t := by rw [Nat.mul_assoc,h,Nat.mul_assoc]
    _ ≡ 54*t [MOD 81] := hcoeff.mul_right t
    _ ≡ 54 [MOD 81] := h54
  exact hout

private def threeUnitOne (n : ℕ) : Prop := ∃ k c : ℕ, n=3^k*c ∧ c%3=1

private theorem threeUnitOne_mul {a b : ℕ} (ha : threeUnitOne a) (hb : threeUnitOne b) :
    threeUnitOne (a*b) := by
  obtain ⟨i,c,rfl,hc⟩ := ha
  obtain ⟨j,d,rfl,hd⟩ := hb
  refine ⟨i+j,c*d,?_,?_⟩
  · rw [pow_add]; ring
  · rw [Nat.mul_mod,hc,hd]

private theorem threeUnitOne_not_fifty_four {n : ℕ} (hn : threeUnitOne n) : n%81≠54 := by
  obtain ⟨k,c,rfl,hc⟩ := hn
  intro h
  by_cases h4 : 4≤k
  · have hd : 81 ∣ 3^k*c := (show 81 ∣ 3^k from pow_dvd_pow 3 h4).trans (dvd_mul_right _ _)
    omega
  · have hk : k≤3 := by omega
    interval_cases k <;> norm_num at h <;> omega

private theorem square_component_unit {p : ℕ} (hp : p.Prime) (hr : p%3=1) :
    threeUnitOne (sigma 1 (p^2)) := by
  let k := p/3
  have heq : p=3*k+1 := by dsimp [k]; omega
  refine ⟨1,3*k^2+3*k+1,?_,by omega⟩
  rw [sigma_one_apply_prime_pow hp,heq]
  simp [sum_range_succ]
  ring

/-- The residual support includes a prime one modulo three at a positive even
exponent of at least four. -/
theorem eleven_three_unit_large_exponent {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t) :
    ∃ p ∈ t.primeFactors, p%3=1 ∧ Even (t.factorization p) ∧ 4≤t.factorization p := by
  obtain ⟨_,sq,_,_,floor⟩ := eleven_cofactor_shape ht h
  by_contra hnone
  have unit {p : ℕ} (hm : p ∈ t.primeFactors) : threeUnitOne (sigma 1 (p^t.factorization p)) := by
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have he := Nat.isSquare_iff_even_factorization.mp sq p hp
    by_cases h1 : p%3=1
    · have hsmall : ¬4≤t.factorization p := fun h4 => hnone ⟨p,hm,h1,he,h4⟩
      have hev := Nat.even_iff.mp he
      have hpos := hp.factorization_pos_of_dvd ht.ne' hd
      rw [show t.factorization p=2 by omega]
      exact square_component_unit hp h1
    · have h0 : ¬3 ∣ p := by
        intro h3
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
        have := floor p hp hd
        omega
      have h2 : p%3=2 := by omega
      exact ⟨0,_,by simp,component_two_mod_three hp h2 he⟩
  have htUnit : threeUnitOne (sigma 1 t) := by
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht.ne']
    exact Finset.prod_induction _ threeUnitOne (fun _ _ => threeUnitOne_mul)
      ⟨0,1,by decide,by decide⟩ (fun _ hp => unit hp)
  exact threeUnitOne_not_fifty_four htUnit (eleven_sigma_mod_eighty_one ht h)

/-- A large exponent at a prime two modulo three entails at least two distinct
residual primes with exponents at least four. -/
theorem eleven_two_large_exponents_of_two_mod_three {t r : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t) (hr : r ∈ t.primeFactors) (hr3 : r%3=2)
    (hr4 : 4≤t.factorization r) :
    2 ≤ (t.primeFactors.filter (fun q => 4≤t.factorization q)).card := by
  obtain ⟨p,hp,hp3,_,hp4⟩ := eleven_three_unit_large_exponent ht h
  exact one_lt_card.mpr ⟨p,mem_filter.mpr ⟨hp,hp4⟩,r,mem_filter.mpr ⟨hr,hr4⟩,by omega⟩

end OddPerfect.FiveThirds
