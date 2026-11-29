module

public import OddPerfect.FiveThirdsIntervalInput
import all OddPerfect.FiveThirdsIntervalInput

/-!
# The fourth free residual prime in the recurring support

BRANCH_MAP: ROOT (five-thirds).
Closure: The exact residual abundancy confines the fourth free prime to the
range covered by the prime-power valuation certificates for this support.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- The literal nine-prime support expands the residual abundancy as a product. -/
theorem prefix_index_product {t u x y p : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hsupp : t.primeFactors = {131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u < x) (hxR : 21491 < x)
    (hxy : x < y) (hyp : y < p) :
    let f := fun b => componentAbundancy b (t.factorization b)
    f 131 * (f 21491 * (f 29 * (f 251 * (f 5231 * (f u * (f x * (f y * f p))))))) =
      (2950753/2815321 : ℚ) := by
  have he := exact_product ht h
  rw [hsupp] at he
  repeat rw [prod_insert (by simp only [mem_insert,mem_singleton]; omega)] at he
  rwa [prod_singleton] at he

/-- Lower bound for a component from an upper bound on its base and a lower bound on its exponent. -/
theorem prefix_index_lower {t b B E : ℕ} (hb : 0 < b) (hB : b ≤ B) (hE : E ≤ t.factorization b) :
    componentAbundancy B E ≤ componentAbundancy b (t.factorization b) :=
  (componentAbundancy_antitone hb hB E).trans ((componentAbundancy_strictMono hb).monotone hE)

/-- Upper bound for a component from a lower bound on its base. -/
theorem prefix_index_upper {t b B : ℕ} (hB : 1 < B) (hle : B ≤ b) :
    componentAbundancy b (t.factorization b) ≤ primeAbundancyLimit B := by
  have hb := hB.trans_le hle
  apply le_trans _ (primeAbundancyLimit_antitone hB hle)
  simpa [primeAbundancyLimit,Nat.cast_sub hb.le] using (componentAbundancy_lt_limit hb (t.factorization b)).le

/-- The shortest lengths at 29, 251 and 5231 allowed by the residual divisor sums. -/
theorem prefix_window_floors {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t) (h : ResidualBalance t)
    (hs : ∀ q ∈ t.primeFactors, q%3=2) (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hp : 5231 < p) : 10 ≤ t.factorization 29 ∧ 6 ≤ t.factorization 251 ∧ 6 ≤ t.factorization 5231 := by
  have adm {z : ℕ} (hz : z ∈ t.primeFactors) (h1 : z ≠ 131) (h2 : z ≠ 21491) (h3 : z ≠ p) :=
    freeBases_admissible (P:=p) ht hsq h hs z (mem_freeBases.mpr ⟨hz,h1,h2,h3⟩)
  have h29 : 29 ∈ t.primeFactors := by simp [hsupp]
  have A := adm h29 (by decide) (by decide) (by omega)
  have B := adm (by simp [hsupp] : 251 ∈ t.primeFactors) (by decide) (by decide) (by omega)
  have C := adm (by simp [hsupp] : 5231 ∈ t.primeFactors) (by decide) (by decide) (by omega)
  have bad {q : ℕ} (hq : q.Prime) (hm : q % 3=1) (hn : ¬q∣13*61^3) :
      ¬q ∣ sigma 1 (29^t.factorization 29) :=
    residual_forbids_component_divisor ht h hs h29 hq hm hn
  have h4 : t.factorization 29 ≠ 4 := by
    intro he
    have H := bad (by norm_num : Nat.Prime 732541) (by decide) (by decide)
    rw [he,sigma_one_apply_prime_pow (by decide : Nat.Prime 29)] at H
    exact H (by decide)
  have h6 : t.factorization 29 ≠ 6 := by
    intro he
    have H := bad (by decide : Nat.Prime 7) (by decide) (by decide)
    rw [he,sigma_one_apply_prime_pow (by decide : Nat.Prime 29)] at H
    exact H (by decide)
  obtain ⟨_,_,_,_,_,a,aa,_⟩ := A
  obtain ⟨_,_,_,_,_,b,bb,bno⟩ := B
  have b4 : t.factorization 251 ≠ 4 := by intro hb; exact bno ⟨by decide, by rw [hb]⟩
  obtain ⟨_,_,_,_,_,c,cc,cno⟩ := C
  have c4 : t.factorization 5231 ≠ 4 := by intro hc; exact cno ⟨by decide, by rw [hc]⟩
  exact ⟨by omega, by omega, by omega⟩

/-- Combine two component bounds whose lower endpoints are at least one. -/
theorem prefix_product_bound {a b c d : ℚ} (ha : 1 ≤ a ∧ a ≤ b) (hc : 1 ≤ c ∧ c ≤ d) :
    1 ≤ a*c ∧ a*c ≤ b*d :=
  ⟨one_le_mul_of_one_le_of_one_le ha.1 hc.1,
    mul_le_mul ha.2 hc.2 (zero_le_one.trans hc.1) (zero_le_one.trans (ha.1.trans ha.2))⟩

private theorem lower_endpoint :
    (2950753/2815321 : ℚ) < componentAbundancy 131 6 *
    (componentAbundancy 21491 6 * (componentAbundancy 29 10 * (componentAbundancy 251 6 *
    (componentAbundancy 5231 6 * (componentAbundancy 5794130 1 *
    (componentAbundancy 25000000000 1 * (1 * 1))))))) := by
  decide +kernel

private theorem upper_endpoint :
    primeAbundancyLimit 131 * (primeAbundancyLimit 21491 * (primeAbundancyLimit 29 *
    (primeAbundancyLimit 251 * (primeAbundancyLimit 5231 * (primeAbundancyLimit 5806243 *
    (primeAbundancyLimit 5000000000 * (primeAbundancyLimit 5000000000 * primeAbundancyLimit (10^31)))))))) <
      (2950753/2815321 : ℚ) := by
  decide +kernel

/-- In the ordered recurring support and the indicated x-range, the fourth free
prime lies in the closed interval used for the valuation certificates. -/
theorem prefix_fourth_prime_window {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u < x) (hx : 5000000000 ≤ x)
    (hx' : x < 25000000000) (hxy : x < y) (hyp : y < p) (hp : 10^31 ≤ p) :
    5794131 ≤ u ∧ u ≤ 5806242 := by
  let f := fun b => componentAbundancy b (t.factorization b)
  have idx := prefix_index_product ht h hsupp hu huR hux (by omega) hxy hyp
  change f 131 * (f 21491 * (f 29 * (f 251 * (f 5231 * (f u * (f x * (f y * f p))))))) = _ at idx
  obtain ⟨e1,e2⟩ := residual_forced_exponent_bounds ht hsq h hs
  obtain ⟨e3,e4,e5⟩ := prefix_window_floors ht hsq h hs hsupp (by omega)
  have epos {z : ℕ} (hz : z ∈ t.primeFactors) : 1 ≤ t.factorization z :=
    (Nat.prime_of_mem_primeFactors hz).factorization_pos_of_dvd ht (Nat.dvd_of_mem_primeFactors hz)
  have eu := epos (by simp [hsupp] : u ∈ t.primeFactors)
  have ex := epos (by simp [hsupp] : x ∈ t.primeFactors)
  have low {b B E : ℕ} (hb : 0 < b) (hB : b ≤ B) (hE : E ≤ t.factorization b) :
      1 ≤ componentAbundancy B E ∧ componentAbundancy B E ≤ f b :=
    ⟨one_le_componentAbundancy _ _,prefix_index_lower hb hB hE⟩
  have up {b B : ℕ} (hB : 1 < B) (hle : B ≤ b) : 1 ≤ f b ∧ f b ≤ primeAbundancyLimit B :=
    ⟨one_le_componentAbundancy _ _,prefix_index_upper hB hle⟩
  constructor
  · by_contra! hsmall
    have lo := prefix_product_bound (low (by decide) (le_refl 131) (by omega : 6 ≤ t.factorization 131))
      (prefix_product_bound (low (by decide) (le_refl 21491) (by omega : 6 ≤ t.factorization 21491))
      (prefix_product_bound (low (by decide) (le_refl 29) e3)
      (prefix_product_bound (low (by decide) (le_refl 251) e4)
      (prefix_product_bound (low (by decide) (le_refl 5231) e5)
      (prefix_product_bound (low (by omega) (by omega : u ≤ 5794130) eu)
      (prefix_product_bound (low (by omega) (by omega : x ≤ 25000000000) ex)
      (prefix_product_bound ⟨le_refl 1,one_le_componentAbundancy y (t.factorization y)⟩
        ⟨le_refl 1,one_le_componentAbundancy p (t.factorization p)⟩)))))))
    have hmax := lo.2.trans_eq idx
    exact (not_lt_of_ge hmax) lower_endpoint
  · by_contra! hlarge
    have hi := prefix_product_bound (up (by decide) (le_refl 131))
      (prefix_product_bound (up (by decide) (le_refl 21491))
      (prefix_product_bound (up (by decide) (le_refl 29))
      (prefix_product_bound (up (by decide) (le_refl 251))
      (prefix_product_bound (up (by decide) (le_refl 5231))
      (prefix_product_bound (up (by decide) (by omega : 5806243 ≤ u))
      (prefix_product_bound (up (by decide) hx)
      (prefix_product_bound (up (by decide) (by omega : 5000000000 ≤ y))
        (up (by decide) hp))))))))
    exact (not_lt_of_ge (idx.symm.trans_le hi.2)) upper_endpoint

end OddPerfect.FiveThirds
