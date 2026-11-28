module

public import OddPerfect.FiveThirdsCofactor
public import OddPerfect.IndexComponent
public import OddPerfect.SteuerwaldFree

/-!
# Residual component lengths at arbitrary exponents of 61

BRANCH_MAP: A1.

Closure: All ordinary components other than 61 with length divisible by three
are excluded under this single arithmetic premise, for every 61 exponent.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction FiveThirdsCofactor

/-- The single exponential Diophantine input for the general-exponent reduction. -/
abbrev MordellThirteenSixtyOne : Prop :=
  ∀ x j : ℕ, x % 3 = 2 → x^2 + x + 1 ≠ 13*61^j

/-- An even exponent gives a square strictly between consecutive squares.
An odd exponent makes the quadratic congruent to −1 modulo 31. -/
theorem quadratic_ne_sixty_one_power {x : ℕ} (hx : 0 < x) (j : ℕ) :
    x^2 + x + 1 ≠ 61^j := by
  intro heq
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hsq : x^2 + x + 1 = (61^k)^2 := by
      simpa [hk, pow_add, pow_two] using heq
    rcases le_or_gt (61^k) x with hle | hgt
    · have := Nat.pow_le_pow_left hle 2
      omega
    · have := Nat.pow_le_pow_left (show x + 1 ≤ 61^k by omega) 2
      nlinarith
  · have hz : (x : ZMod 31)^2 + x + 1 = (61 : ZMod 31)^j := by
      simpa using congrArg (fun n : ℕ => (n : ZMod 31)) heq
    have hodd : (61 : ZMod 31)^j = -1 := by
      rw [hk, pow_add, pow_mul, show (61 : ZMod 31)^2 = 1 by decide, one_pow, one_mul, pow_one]
      decide
    have hcheck : ∀ y : ZMod 31, y^2 + y + 1 ≠ -1 := by decide
    exact hcheck x (hz.trans hodd)

/-- Any length divisible by three yields one of just two exact shapes for
its quadratic output, irrespective of the exponent of 61 in the cofactor. -/
theorem quadratic_output_of_cofactor_length {v p : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61)
    (hp : p ∈ v.primeFactors) (hlen : 3 ∣ v.factorization p + 1) :
    ∃ j : ℕ, p^2 + p + 1 = 61^j ∨ p^2 + p + 1 = 13*61^j := by
  let G := p^2 + p + 1
  have hg : G ≠ 0 := by dsimp [G]; omega
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h3v := Nat.prime_three.coprime_iff_not_dvd.mp
    ((cofactor_shape hv h).2.2.1.coprime_dvd_left (by decide : 3 ∣ 2*3*5*13))
  have hcomp : sigma 1 (p^v.factorization p) ∣ sigma 1 v := by
    rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hv.ne']
    exact Finset.dvd_prod_of_mem _ hp
  have hσ : sigma 1 (p^2) = G := by
    rw [sigma_one_apply_prime_pow hprime]
    simp [G, Finset.sum_range_succ]
    ring
  have hd : G ∣ 65*v := by
    rw [← h, ← hσ]
    exact dvd_mul_of_dvd_right ((IndexComponent.sigma_dvd_of_length_dvd hprime hlen).trans hcomp) _
  let c := ordCompl[61] G
  have hcG : c ∣ G := Nat.ordCompl_dvd G 61
  have hc61 : ¬61 ∣ c := Nat.not_dvd_ordCompl (by decide : Nat.Prime 61) hg
  have hcv : c.Coprime v := by
    apply Nat.coprime_of_dvd
    intro q hq hqc hqv
    rcases prime_dvd_sq_add_self_add_one hq (hqc.trans hcG) with rfl | hq1
    · exact h3v hqv
    · exact hc61 (hs q (Nat.mem_primeFactors.mpr ⟨hq, hqv, hv.ne'⟩) hq1 ▸ hqc)
  have hc5 : c.Coprime 5 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
    (fun hc => by
      rcases prime_dvd_sq_add_self_add_one (by decide : Nat.Prime 5) (hc.trans hcG) with h | h
      all_goals omega) |>.symm
  have hc65 : c ∣ 65 := hcv.dvd_of_dvd_mul_right (hcG.trans hd)
  have hc13 : c ∣ 13 := hc5.dvd_of_dvd_mul_left (show c ∣ 5*13 from hc65)
  have hG : G = 61^(G.factorization 61) * c := (Nat.ordProj_mul_ordCompl_eq_self G 61).symm
  refine ⟨G.factorization 61, ?_⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hc13 with hc | hc
  · exact Or.inl (by simpa only [hc, mul_one] using hG)
  · exact Or.inr (by simpa only [hc, Nat.mul_comm _ 13] using hG)

/-- With the indicated Mordell input, every residual prime except 61 has
component length prime to three, including at all higher exponents of 61. -/
theorem three_not_dvd_cofactor_length_of_mordell (hm : MordellThirteenSixtyOne)
    {v p : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61)
    (hp : p ∈ v.primeFactors) (hne : p ≠ 61) :
    ¬ 3 ∣ v.factorization p + 1 := by
  intro hlen
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h3v := Nat.prime_three.coprime_iff_not_dvd.mp
    ((cofactor_shape hv h).2.2.1.coprime_dvd_left (by decide : 3 ∣ 2*3*5*13))
  have h0 : p % 3 ≠ 0 := by
    intro hz
    exact h3v ((Nat.dvd_of_mod_eq_zero hz).trans (Nat.dvd_of_mem_primeFactors hp))
  have h1 : p % 3 ≠ 1 := fun h => hne (hs p hp h)
  obtain ⟨j, he | he⟩ := quadratic_output_of_cofactor_length hv h hs hp hlen
  · exact quadratic_ne_sixty_one_power hprime.pos j he
  · exact hm p j (by omega) he

end OddPerfect.FiveThirds
