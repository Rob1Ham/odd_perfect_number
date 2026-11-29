module

public import OddPerfect.FermatOrdinaryCount
public import OddPerfect.FiveThirdsSuppliers
import all OddPerfect.FermatEuler
import Mathlib.Tactic.NormNum.Prime

/-!
# Counting residual primes one modulo a Fermat prime

BRANCH_MAP: A1.
Closure: rule out every exact-four candidate containing 257 and at most fourteen distinct prime divisors.
The fixed Euler component 5 has divisor sum 6, so the entire 257-adic
valuation comes from ordinary components in Nielsen's counting argument.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private abbrev fixedPart : ℕ := 5*(3^2*13^2*61^4)

private theorem fixed_factors : fixedPart.primeFactors = {3,5,13,61} := by
  rw [fixedPart,Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_pow _ (by decide : 2 ≠ 0),Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
    Nat.primeFactors_pow _ (by decide : 4 ≠ 0),
    (by decide : Nat.Prime 3).primeFactors,(by decide : Nat.Prime 5).primeFactors,
    (by decide : Nat.Prime 13).primeFactors,(by decide : Nat.Prime 61).primeFactors]
  ext p; simp; tauto

private theorem support_fermat_eq {u F : ℕ} (hu : u ≠ 0) (hF : 61 < F) :
    oneModSupport (fixedPart*u) F = u.primeFactors.filter (fun q => q%F=1) := by
  rw [oneModSupport,Nat.primeFactors_mul (by decide) hu,fixed_factors,filter_union]
  have empty : ({3,5,13,61} : Finset ℕ).filter (fun p => F ∣ p-1) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro p hp hd
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> have := Nat.le_of_dvd (by decide) hd <;> omega
  rw [empty,empty_union]
  ext p
  simp only [mem_filter]
  have h1 : 1%F=1 := Nat.mod_eq_of_lt (by omega)
  constructor <;> rintro ⟨hp,hm⟩ <;> refine ⟨hp,?_⟩
  · have he := (Nat.modEq_iff_dvd' (Nat.prime_of_mem_primeFactors hp).one_lt.le).mpr hm
    change 1%F = p%F at he
    exact Eq.trans he.symm h1
  · apply (Nat.modEq_iff_dvd' (Nat.prime_of_mem_primeFactors hp).one_lt.le).mp
    change 1%F=p%F
    rw [h1,hm]

/-- At any Fermat prime greater than the four fixed bases, the entire
ordinary-supplier count takes place inside the residual cofactor. -/
theorem residual_fermat_exponent_bound {u F k : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (prime : F.Prime) (large : 61 < F) (power : F-1 = 2^k) :
    let t := (u.primeFactors.filter (fun p => p%F=1)).card
    u.factorization F ≤ t*(t-1) := by
  let m := 3^2*13^2*(61^4*u)
  let N := 5*m
  have mpos : 0 < m := by dsimp [m]; exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hu))
  have no61 : ¬61 ∣ u := by
    intro hd
    have := hs 61 (Nat.mem_primeFactors.mpr ⟨by decide,hd,hu⟩)
    omega
  have hv := (FiveThirdsCofactor.sixty_one_fourth_iff no61).mpr h
  obtain ⟨_,hperf,h5⟩ := FiveThirdsCofactor.perfect_of_cofactor
    (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hu)) hv
  change N.Perfect at hperf
  change ¬5 ∣ m at h5
  have sq : IsSquare m := by
    obtain ⟨v,hv⟩ := hsq
    refine ⟨3*13*61^2*v,?_⟩
    dsimp [m]; rw [hv]; ring
  have skip (p : ℕ) (hp : p ∈ N.primeFactors) (ho : Odd (N.factorization p)) :
      ¬F ∣ sigma 1 (p^N.factorization p) := by
    have hf : N.factorization p = (5:ℕ).factorization p + m.factorization p := by
      simp only [N,Nat.factorization_mul (by decide : (5:ℕ) ≠ 0) mpos.ne',Finsupp.add_apply]
    by_cases hpe : p=5
    · subst p
      rw [hf,(by decide : Nat.Prime 5).factorization_self,
        Nat.factorization_eq_zero_of_not_dvd h5,add_zero,
        show sigma 1 (5^1) = 6 by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have hn : ¬p ∣ 5 := fun hd => hpe ((Nat.prime_dvd_prime_iff_eq hp' (by decide)).mp hd)
      rw [hf,Nat.factorization_eq_zero_of_not_dvd hn,zero_add] at ho
      exact False.elim ((Nat.not_odd_iff_even.mpr (Nat.isSquare_iff_even_factorization.mp sq p hp')) ho)
  have bound := fermat_exponent_le_ordinary_pairs hperf prime (prime.odd_of_ne_two (by omega)) power skip
  have form : N = fixedPart*u := by dsimp [N,m,fixedPart]; ring
  have away : ¬ F ∣ fixedPart := by
    intro hd
    have hm := Nat.mem_primeFactors.mpr ⟨prime,hd,(by decide : fixedPart ≠ 0)⟩
    rw [fixed_factors] at hm
    simp only [mem_insert,mem_singleton] at hm
    omega
  rw [form,support_fermat_eq hu large,Nat.factorization_mul (by decide) hu,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd away,zero_add] at bound
  exact bound

/-- An exponent at least 22 at a large Fermat prime requires six distinct
residual primes congruent to one modulo that prime. -/
theorem residual_fermat_six {u F k : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (prime : F.Prime) (large : 61 < F) (power : F-1 = 2^k) (he : 22 ≤ u.factorization F) :
    6 ≤ (u.primeFactors.filter (fun p => p%F=1)).card := by
  have bound := residual_fermat_exponent_bound hu hsq h hs prime large power
  dsimp only at bound
  by_contra! few
  have cap := Nat.mul_le_mul (show (u.primeFactors.filter (fun p => p%F=1)).card ≤ 5 by omega)
    (show (u.primeFactors.filter (fun p => p%F=1)).card-1 ≤ 4 by omega)
  omega

/-- The length count at 257 under its certified exponent lower bound. -/
theorem residual_257_six {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (he : 22 ≤ u.factorization 257) :
    6 ≤ (u.primeFactors.filter (fun p => p%257=1)).card :=
  residual_fermat_six (k:=8) hu hsq h hs (by norm_num) (by decide) (by decide) he

end OddPerfect.FiveThirds
