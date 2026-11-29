module

public import Mathlib.Data.ZMod.Basic
public import OddPerfect.FiveThirdsGeneralExponents
public import OddPerfect.FiveThirdsEisensteinDescent
public import OddPerfect.FiveThirdsCubeSieve
public import OddPerfect.FiveThirdsSixtyOneLengths
import Mathlib.Tactic.Linarith

/-!
# The quadratic output 13 times a power of 61

BRANCH_MAP: A1.
Closure: The only natural solution of x²+x+1 = 13·61ʲ has x = 3.
This excludes length multiples of three for every residual base two modulo three.

Bennett and Ghadermarzi, *Mordell's equation: a classical approach*, report
(52, ±364) at k = −8112. Only the abscissa of a nonnegative integral point
is required for the first proof. The second proof extracts an Eisenstein cube
and checks its coefficient modulo 2, 3 and 61, eliminating the table premise.
-/

public section

namespace OddPerfect.FiveThirds

/-- The part of the published row at −8112 needed for this application. -/
def Mordell8112 : Prop := ∀ X Y : ℕ, Y^2 + 8112 = X^3 → X = 52

private theorem mod_seven : ∀ (a : ZMod 7) (i : Fin 6),
    a^2+a+1 = 13*61^i.val → i.val = 0 ∨ i.val = 2 ∨ i.val = 3 := by decide +kernel

private theorem mod_ninety_seven : ∀ (a : ZMod 97) (i : Fin 6),
    a^2+a+1 = 13*61^i.val → i.val ≠ 2 := by decide +kernel

private theorem period_six {R : Type*} [Monoid R] {a : R} (h : a^6 = 1) (j : ℕ) :
    a^(j % 6) = a^j := by
  conv_rhs => rw [← Nat.mod_add_div j 6, pow_add, pow_mul, h, one_pow, mul_one]

/-- The two finite residue tests suffice for all exponents. -/
theorem three_dvd_quadratic_output_exponent {x j : ℕ} (h : x^2+x+1 = 13*61^j) : 3 ∣ j := by
  let i : Fin 6 := ⟨j%6, Nat.mod_lt _ (by decide)⟩
  have hmod (m : ℕ) (hm : (61 : ZMod m)^6 = 1) :
      (x : ZMod m)^2+x+1 = 13*61^i.val := by
    rw [show i.val = j%6 from rfl, period_six hm]
    exact_mod_cast congrArg (fun a : ℕ => (a : ZMod m)) h
  have h7 := mod_seven x i (hmod 7 (by decide))
  have h97 := mod_ninety_seven x i (hmod 97 (by decide))
  change j % 6 = 0 ∨ j % 6 = 2 ∨ j % 6 = 3 at h7
  change j % 6 ≠ 2 at h97
  omega

/-- Specializing the published integral-point result yields the complete
nonnegative solution of the quadratic output equation. -/
theorem quadratic_output_of_mordell8112 (ht : Mordell8112) {x j : ℕ}
    (h : x^2+x+1 = 13*61^j) : x = 3 ∧ j = 0 := by
  obtain ⟨k, hk⟩ := three_dvd_quadratic_output_exponent h
  rw [hk, Nat.mul_comm 3 k, pow_mul] at h
  have hpoint : (52*(2*x+1))^2 + 8112 = (52*61^k)^3 := by
    nlinarith only [h]
  have hX := ht _ _ hpoint
  rw [hX] at hpoint
  have heq : 52*(2*x+1) = 364 :=
    (Nat.pow_left_injective (by decide : 2 ≠ 0)) (by
      change (52*(2*x+1))^2 = 132496
      omega)
  have hx : x = 3 := by omega
  have hk0 : k = 0 := by
    by_contra hne
    have := one_lt_pow₀ (by decide : 1 < (61:ℕ)) hne
    omega
  exact ⟨hx, by simp [hk, hk0]⟩

/-- The exact table premise suffices for all the general cofactor exponents. -/
theorem cofactor_exponents_of_mordell8112 (ht : Mordell8112)
    {v p : ℕ} (hv : 0 < v) (h : 61 * ArithmeticFunction.sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61)
    (hp : p ∈ v.primeFactors) (hne : p ≠ 61) :
    v.factorization p % 6 = 0 ∨ v.factorization p % 6 = 4 := by
  have hm : MordellThirteenSixtyOne := by
    intro x j hx heq
    have := (quadratic_output_of_mordell8112 ht heq).1
    omega
  have hn := three_not_dvd_cofactor_length_of_mordell hm hv h hs hp hne
  have he := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp
    (FiveThirdsCofactor.cofactor_shape hv h).2.1 p (Nat.prime_of_mem_primeFactors hp))
  omega

/-- A direct Eisenstein-integer proof of the specialized equation. It
classifies all natural solutions without an integral-point hypothesis. -/
theorem quadratic_output_classification {x j : ℕ} :
    x^2+x+1 = 13*61^j ↔ x = 3 ∧ j = 0 := by
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := three_dvd_quadratic_output_exponent h
    cases k with
    | zero =>
      norm_num at h ⊢
      have hp : (x : ℤ)^2+x=12 := by exact_mod_cast h
      have hf : ((x:ℤ)-3)*(x+4) = 0 := by nlinarith
      rcases mul_eq_zero.mp hf with H | H <;> omega
    | succ k =>
      obtain ⟨a,b,u,v,hn,hd,he⟩ := eisenstein_cube_coordinates (Nat.succ_pos _) h
      exact (no_eisenstein_cube_coordinates hn hd he).elim
  · rintro ⟨rfl,rfl⟩; decide

/-- For every exponent at 61, all primes of the positive 65/61 cofactor
have exponent zero or four modulo six when only 61 may be one modulo three. -/
theorem cofactor_exponents_mod_six {v p : ℕ} (hv : 0 < v)
    (h : 61 * ArithmeticFunction.sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61) (hp : p ∈ v.primeFactors) :
    v.factorization p % 6 = 0 ∨ v.factorization p % 6 = 4 := by
  by_cases he : p = 61
  · subst p
    exact Or.inr (sixty_one_exponent_mod_six hv h hs)
  have hm : MordellThirteenSixtyOne := by
    intro x j hx hj
    have := (quadratic_output_classification.mp hj).1
    omega
  have hn := three_not_dvd_cofactor_length_of_mordell hm hv h hs hp he
  have even := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp
    (FiveThirdsCofactor.cofactor_shape hv h).2.1 p (Nat.prime_of_mem_primeFactors hp))
  omega

end OddPerfect.FiveThirds
