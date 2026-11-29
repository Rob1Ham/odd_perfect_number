module

public import OddPerfect.FiveThirdsMordell
import all OddPerfect.FiveThirdsFiftyTwo
import OddPerfect.TothAbundancy
import Mathlib.Tactic.NormNum.Prime

/-!
# A third prime accompanying 23 and 401

BRANCH_MAP: A1.
Closure: Forbid every cofactor containing 23, 401 and any separate prime
at most 28199 other than 61. The prime 292561 in the length-five sum at 23
forces its exponent to at least six. Four lower bounds on the prime-power
abundancies then exceed the cofactor index 65/61.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- At 23 every length divisible by five would force the additional prime
292561, which is one modulo three. -/
theorem five_not_dvd_twenty_three_length {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61)
    (h23 : 23 ∈ v.primeFactors) : ¬5 ∣ v.factorization 23+1 := by
  intro len
  have hq : Nat.Prime 292561 := by norm_num
  have component := (IndexComponent.sigma_dvd_of_length_dvd (e := 4)
    (by decide : Nat.Prime 23) len).trans (component_divides hv h23)
  have value : sigma 1 (23^4) = 292561 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
    decide
  rw [value] at component
  have qv := (hq.dvd_mul.mp (show 292561 ∣ 65*v from h ▸ dvd_mul_of_dvd_right component 61)).resolve_left
    (by decide : ¬292561 ∣ 65)
  exact (by decide : 292561 ≠ 61) (hs _ (Nat.mem_primeFactors.mpr ⟨hq,qv,hv.ne'⟩) (by decide))

/-- In the cofactor of index 65/61, every prime other than 23, 401 and 61
exceeds 28199 when 23 and 401 are both present. -/
theorem twenty_three_four_o_one_third_prime_gt {v r : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61)
    (h23 : 23 ∈ v.primeFactors) (h401 : 401 ∈ v.primeFactors) (hr : r ∈ v.primeFactors)
    (r23 : r ≠ 23) (r401 : r ≠ 401) (r61 : r ≠ 61) : 28199 < r := by
  by_contra! small
  let f := fun p => componentAbundancy p (v.factorization p)
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv h).2.2.2, hv.ne'⟩
  have four {p} (hp : p ∈ v.primeFactors) : 4 ≤ v.factorization p := by
    have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hv.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    have mod := cofactor_exponents_mod_six hv h hs hp
    omega
  have floor {p k : ℕ} (hp : p ∈ v.primeFactors) (hk : k ≤ v.factorization p) :
      componentAbundancy p k ≤ f p :=
    (componentAbundancy_strictMono (Nat.prime_of_mem_primeFactors hp).pos).monotone hk
  have len := five_not_dvd_twenty_three_length hv h hs h23
  have e23 := cofactor_exponents_mod_six hv h hs h23
  have h4 := four h23
  have f23 := floor h23 (show 6 ≤ v.factorization 23 by omega)
  have f61 := floor h61 (four h61)
  have f401 := floor h401 (four h401)
  have fr := (componentAbundancy_antitone (Nat.prime_of_mem_primeFactors hr).pos small 4).trans
    (floor hr (four hr))
  have eqn := OddPerfect.Toth.sigma_ratio_product hv
  have ratio : (sigma 1 v : ℚ)/v = 65/61 := by
    apply (div_eq_div_iff (by exact_mod_cast hv.ne') (by norm_num)).mpr
    exact_mod_cast (show sigma 1 v * 61 = 65*v by simpa [Nat.mul_comm 61] using h)
  rw [ratio] at eqn
  change (65/61 : ℚ) = v.primeFactors.prod f at eqn
  have sub : ({r,61,23,401} : Finset ℕ) ⊆ v.primeFactors := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have rest := prod_le_prod_of_subset_of_one_le₀ (f := f) sub
    (fun p _ => zero_le_one.trans (one_le_componentAbundancy p _))
    (fun p _ _ => one_le_componentAbundancy p _)
  rw [prod_insert (by simp [r61,r23,r401] : r ∉ ({61,23,401} : Finset ℕ)),
    prod_insert (by decide : 61 ∉ ({23,401} : Finset ℕ)),
    prod_insert (by decide : 23 ∉ ({401} : Finset ℕ)),prod_singleton] at rest
  have mul_low {a b x y : ℚ} (ax : a ≤ x) (by' : b ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a*b ≤ x*y := mul_le_mul ax by' hb (ha.trans ax)
  have nonneg (p k : ℕ) := zero_le_one.trans (one_le_componentAbundancy p k)
  have bounds := mul_low fr (mul_low f61 (mul_low f23 f401 (nonneg _ _) (nonneg _ _))
    (nonneg _ _) (mul_nonneg (nonneg _ _) (nonneg _ _))) (nonneg _ _)
    (mul_nonneg (nonneg _ _) (mul_nonneg (nonneg _ _) (nonneg _ _)))
  have excess : (65/61 : ℚ) < componentAbundancy 28199 4 *
      (componentAbundancy 61 4 * (componentAbundancy 23 6 * componentAbundancy 401 4)) := by
    unfold componentAbundancy
    decide +kernel
  exact excess.not_ge (bounds.trans (rest.trans eqn.ge))

end OddPerfect.FiveThirds
