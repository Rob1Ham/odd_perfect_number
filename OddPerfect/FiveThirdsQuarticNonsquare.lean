module

public import OddPerfect.FiveThirdsElevenJointSupply
public import OddPerfect.Reciprocity
import Mathlib.Tactic.NormNum.Prime

/-!
# Nonsquare residues in the single-large-prime family

BRANCH_MAP: FIVE_THIRDS_ELEVEN_FOURTHS. Whenever 3221 is a nonsquare modulo
a prime r two modulo three, every copy of r must come from the single
named component outside 3221. Its valuation must be even.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- At a nonsquare residue of 3221 the single selected component has even
valuation, independently of both selected exponents. -/
theorem eleven_unique_high_nonsquare_even {t a r : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t) (ha : a∈t.primeFactors) (hne : a≠3221)
    (hall : ∀ p∈t.primeFactors, p≠3221 → p≠a → t.factorization p=2)
    (hr : r.Prime) (h3 : r%3=2) (hns : ¬IsSquare ((3221 : ℕ) : ZMod r)) :
    Even ((sigma 1 (a^t.factorization a)).factorization r) := by
  have hp : Nat.Prime 3221 := by norm_num
  have he := Nat.isSquare_iff_even_factorization.mp (eleven_cofactor_shape ht h).2.1 3221 hp
  have hd : ¬r ∣ sigma 1 (3221^t.factorization 3221) :=
    fun hd => hns (isSquare_of_dvd_sigma_even hp hr he hd)
  have hne' : r≠3221 := by
    rintro rfl
    rw [ZMod.natCast_self] at hns
    exact hns ⟨0,by simp⟩
  have par := eleven_unique_high_product_even ht h ha hne hall hr h3 hne'
  rw [Nat.factorization_mul
    (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors ha).ne_zero)).ne'
    (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hd, add_zero] at par
  exact par

/-- For a quartic supplier, divisibility of its explicit geometric sum by
an eligible prime forces divisibility by the square of that prime. -/
theorem eleven_unique_quartic_nonsquare_dvd_sq {t a r : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t) (ha : a∈t.primeFactors) (hne : a≠3221)
    (hall : ∀ p∈t.primeFactors, p≠3221 → p≠a → t.factorization p=2)
    (hex : t.factorization a=4) (hr : r.Prime) (h3 : r%3=2)
    (hns : ¬IsSquare ((3221 : ℕ) : ZMod r))
    (hd : r ∣ (1+a+a^2+a^3+a^4)) : r^2 ∣ (1+a+a^2+a^3+a^4) := by
  have par := eleven_unique_high_nonsquare_even ht h ha hne hall hr h3 hns
  rw [hex, sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors ha)] at par
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] at par
  have hpos : 0<1+a+a^2+a^3+a^4 := by omega
  apply (hr.pow_dvd_iff_le_factorization hpos.ne').mpr
  have := hr.factorization_pos_of_dvd hpos.ne' hd
  have := Nat.even_iff.mp par
  omega

private theorem eligible_101 : ¬IsSquare ((3221 : ℕ) : ZMod 101) := by
  intro ⟨s,hs⟩
  exact (by decide +kernel : ∀ s : ZMod 101, ((3221 : ℕ) : ZMod 101) ≠ s*s) s hs

/-- The prime 101 imposes a test at every quartic base and every exponent at 3221. -/
theorem eleven_unique_quartic_101_dvd_sq {t a : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t) (ha : a∈t.primeFactors) (hne : a≠3221)
    (hall : ∀ p∈t.primeFactors, p≠3221 → p≠a → t.factorization p=2)
    (hex : t.factorization a=4) (hd : 101 ∣ (1+a+a^2+a^3+a^4)) :
    10201 ∣ (1+a+a^2+a^3+a^4) :=
  eleven_unique_quartic_nonsquare_dvd_sq ht h ha hne hall hex (by norm_num) (by decide) eligible_101 hd

private abbrev quartic (x : ℕ) := 1+x+x^2+x^3+x^4

private theorem quartic_modEq {m x y : ℕ} (h : x ≡ y [MOD m]) : quartic x ≡ quartic y [MOD m] :=
  ((((Nat.ModEq.refl (n:=m) 1).add h).add (h.pow 2)).add (h.pow 3)).add (h.pow 4)

/-- The four base classes whose quartic sum is divisible by 101. -/
theorem quartic_roots_mod_101 (a : ℕ) :
    101 ∣ (1+a+a^2+a^3+a^4) ↔ a%101=36 ∨ a%101=84 ∨ a%101=87 ∨ a%101=95 := by
  have check : ∀ i : Fin 101, 101 ∣ quartic i.val ↔
      i.val=36 ∨ i.val=84 ∨ i.val=87 ∨ i.val=95 := by decide +kernel
  exact ((quartic_modEq (Nat.mod_modEq a 101)).dvd_iff (dvd_refl 101)).symm.trans
    (check ⟨a%101,Nat.mod_lt _ (by decide)⟩)

private theorem lift_table (j : Fin 101) :
    (10201 ∣ quartic (36+101*j.val) ↔ j.val=18) ∧
    (10201 ∣ quartic (84+101*j.val) ↔ j.val=96) ∧
    (10201 ∣ quartic (87+101*j.val) ↔ j.val=37) ∧
    (10201 ∣ quartic (95+101*j.val) ↔ j.val=48) := by
  revert j
  decide +kernel

/-- Each of the four roots modulo 101 has exactly one lift modulo its square. -/
theorem quartic_roots_mod_10201 (a : ℕ) :
    10201 ∣ (1+a+a^2+a^3+a^4) ↔ a%10201=1854 ∨ a%10201=9780 ∨
      a%10201=3824 ∨ a%10201=4943 := by
  let x := a%10201
  have hx : x<10201 := Nat.mod_lt _ (by decide)
  let j : Fin 101 := ⟨x/101,by omega⟩
  have hdecomp : x%101 + 101*j.val = x := Nat.mod_add_div x 101
  have hlow : x%101 = a%101 := Nat.mod_mod_of_dvd _ (by decide : 101 ∣ 10201)
  have hred := (quartic_modEq (Nat.mod_modEq a 10201)).dvd_iff (dvd_refl 10201)
  constructor
  · intro hd
    have hroot := (quartic_roots_mod_101 a).mp (dvd_trans (by decide : 101 ∣ 10201) hd)
    have hv : 10201 ∣ quartic (x%101 + 101*j.val) := by
      rw [hdecomp]
      exact hred.mpr hd
    change x=1854 ∨ x=9780 ∨ x=3824 ∨ x=4943
    rcases hroot with h|h|h|h
    · rw [hlow,h] at hv
      have := (lift_table j).1.mp hv
      exact Or.inl (by omega)
    · rw [hlow,h] at hv
      have := (lift_table j).2.1.mp hv
      exact Or.inr (Or.inl (by omega))
    · rw [hlow,h] at hv
      have := (lift_table j).2.2.1.mp hv
      exact Or.inr (Or.inr (Or.inl (by omega)))
    · rw [hlow,h] at hv
      have := (lift_table j).2.2.2.mp hv
      exact Or.inr (Or.inr (Or.inr (by omega)))
  · intro hs
    apply hred.mp
    rcases hs with h|h|h|h <;> rw [h] <;> decide +kernel

/-- In the quartic branch, any base in the four root classes modulo 101 must
belong to one of their four surviving lifts modulo 10201. -/
theorem eleven_unique_quartic_101_lifts {t a : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t) (ha : a∈t.primeFactors) (hne : a≠3221)
    (hall : ∀ p∈t.primeFactors, p≠3221 → p≠a → t.factorization p=2)
    (hex : t.factorization a=4)
    (hroot : a%101=36 ∨ a%101=84 ∨ a%101=87 ∨ a%101=95) :
    a%10201=1854 ∨ a%10201=9780 ∨ a%10201=3824 ∨ a%10201=4943 :=
  (quartic_roots_mod_10201 a).mp
    (eleven_unique_quartic_101_dvd_sq ht h ha hne hall hex ((quartic_roots_mod_101 a).mpr hroot))

end OddPerfect.FiveThirds
