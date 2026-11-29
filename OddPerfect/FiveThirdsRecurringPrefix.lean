module

public import OddPerfect.FiveThirdsPrefixExponent
public import OddPerfect.FiveThirdsPrefixWindow
public import OddPerfect.FiveThirdsPrefixCandidates
public import OddPerfect.FiveThirdsPrefixCrossing
import OddPerfect.FiveThirdsNineLargePrime

/-!
# The ordered residual support beginning with 29, 251 and 5231

BRANCH_MAP: ROOT (five-thirds).
Closure: For the ordered recurring support in the specified x interval, the
index and integrality of x give both auxiliary size bounds. The formal
valuation and order arguments then fix the largest exponent at 34.
-/

public section

namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

private abbrev target : ℚ := 2950753/2815321
private abbrev ratio : ℚ := 301795217999821000000/301795165901386651409

private abbrev lowFixed : ℚ := componentAbundancy 131 16 * componentAbundancy 21491 16 *
  componentAbundancy 29 46 * componentAbundancy 251 28 * componentAbundancy 5231 6
private abbrev highFixed : ℚ := primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
  primeAbundancyLimit 29 * primeAbundancyLimit 251 * primeAbundancyLimit 5231

private theorem lower_fixed_index : target ≤ lowFixed * (ratio + 1/10^25) := by decide +kernel
private theorem upper_fixed_index : highFixed * ratio = target := by decide +kernel

/-- The first crossing is already a lower bound for x. The upper index at
the next integer also bounds the second-largest prime. -/
theorem prefix_crossing_and_second_prime_lt {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5794131 ≤ u) (hu' : u ≤ 5806242) (hux : u < x) (hxy : x < y) (hyp : y < p) :
    prefixCrossing u < x ∧ y < 10^24 := by
  let f := fun b => componentAbundancy b (t.factorization b)
  have idx := prefix_index_product ht h hsupp (by omega) (by omega) hux (by omega) hxy hyp
  change f 131 * (f 21491 * (f 29 * (f 251 * (f 5231 * (f u * (f x * (f y * f p))))))) = target at idx
  have um : u ∈ t.primeFactors := by simp [hsupp]
  have h6 : u%6=5 := by
    have hh := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors um).odd_of_ne_two (by omega))
    have h3 := hs u um; omega
  have ⟨hw,loCut,hiCut⟩ := prefixCrossing_bounds hu hu' h6
  have lower {b B E : ℕ} (hb : 0 < b) (hB : b ≤ B) (hE : E ≤ t.factorization b) :
      1 ≤ componentAbundancy B E ∧ componentAbundancy B E ≤ f b :=
    ⟨one_le_componentAbundancy _ _,prefix_index_lower hb hB hE⟩
  have upper {b B : ℕ} (hB : 1 < B) (hle : B ≤ b) : 1 ≤ f b ∧ f b ≤ primeAbundancyLimit B :=
    ⟨one_le_componentAbundancy _ _,prefix_index_upper hB hle⟩
  have hcross : prefixCrossing u < x := by
    by_contra! hxW
    have small (q : ℕ) (hq : q ∈ t.primeFactors) (hq' : q < 1386660) :
        q ∈ ({131,21491,29,251,5231} : Finset ℕ) := by
      rw [hsupp] at hq; simp only [mem_insert,mem_singleton] at hq ⊢; omega
    obtain ⟨d29,d251⟩ := prefix_fixed_exponent_floors ht hsq h hs small (by simp [hsupp]) (by simp [hsupp])
    obtain ⟨d131,d21491⟩ := residual_forced_exponent_bounds ht hsq h hs
    have d5231 := (prefix_window_floors ht hsq h hs hsupp (by omega)).2.2
    have floor4 {z : ℕ} (hz : z ∈ t.primeFactors) : 4 ≤ t.factorization z := by
      have hzpr := Nat.prime_of_mem_primeFactors hz
      have he := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq z hzpr)
      have hp := hzpr.factorization_pos_of_dvd ht (Nat.dvd_of_mem_primeFactors hz)
      have h3 := three_not_dvd_residual_length ht h hs hz
      omega
    have low := prefix_product_bound (lower (by decide) (le_refl 131) (by omega : 16 ≤ t.factorization 131))
      (prefix_product_bound (lower (by decide) (le_refl 21491) (by omega : 16 ≤ t.factorization 21491))
      (prefix_product_bound (lower (by decide) (le_refl 29) d29)
      (prefix_product_bound (lower (by decide) (le_refl 251) d251)
      (prefix_product_bound (lower (by decide) (le_refl 5231) d5231)
      (prefix_product_bound (lower (by omega) (le_refl u) (floor4 um))
      (prefix_product_bound (lower (by omega) hxW (floor4 (by simp [hsupp])))
      (prefix_product_bound ⟨le_refl 1,one_le_componentAbundancy y (t.factorization y)⟩
        ⟨le_refl 1,one_le_componentAbundancy p (t.factorization p)⟩)))))))
    have bound : lowFixed * (componentAbundancy u 4 * componentAbundancy (prefixCrossing u) 4) ≤ target := by
      simpa only [lowFixed,mul_assoc,one_mul,mul_one] using low.2.trans_eq idx
    have hpos : 0 < lowFixed := by decide +kernel
    exact ((lower_fixed_index.trans_lt (mul_lt_mul_of_pos_left loCut hpos))).not_ge bound
  refine ⟨hcross, ?_⟩
  by_contra! hlarge
  have xge : prefixCrossing u+1 ≤ x := by omega
  have high := prefix_product_bound (upper (by decide) (le_refl 131))
    (prefix_product_bound (upper (by decide) (le_refl 21491))
    (prefix_product_bound (upper (by decide) (le_refl 29))
    (prefix_product_bound (upper (by decide) (le_refl 251))
    (prefix_product_bound (upper (by decide) (le_refl 5231))
    (prefix_product_bound (upper (by omega) (le_refl u))
    (prefix_product_bound (upper (by omega) xge)
    (prefix_product_bound (upper (by decide) hlarge) (upper (by decide) (hlarge.trans hyp.le)))))))))
  have bound : target ≤ highFixed * (primeAbundancyLimit u * primeAbundancyLimit (prefixCrossing u+1) *
      primeAbundancyLimit (10^24)^2) := by
    simpa only [highFixed,pow_two,mul_assoc] using idx.symm.trans_le high.2
  have hpos : 0 < highFixed := by decide +kernel
  exact (not_lt_of_ge bound) ((mul_lt_mul_of_pos_left hiCut hpos).trans_eq upper_fixed_index)

/-- From the ordered support and the interval for x alone, the fourth free prime
belongs to the certified finite set, the second-largest is below 10^24, and the
largest prime has exponent 34 and cannot contribute a factor 13. -/
theorem recurring_prefix_exponent_and_bounds {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u < x) (hxy : x < y) (hyp : y < p)
    (hx : 5000000000 ≤ x) (hx' : x < 25000000000) :
    u ∈ prefixCandidates ∧ y < 10^24 ∧ t.factorization p = 34 ∧
    ¬13 ∣ sigma 1 (p^t.factorization p) := by
  have card : t.primeFactors.card ≤ 9 := by
    have eqn : t.primeFactors = ([131,21491,29,251,5231,u,x,y,p] : List ℕ).toFinset := by simpa using hsupp
    rw [eqn]; exact ([131,21491,29,251,5231,u,x,y,p] : List ℕ).toFinset_card_le
  obtain ⟨r,hr,hrbig⟩ := residual_prime_gt_ten_pow_thirty_one ht hsq h hs card
  have pbig : 10^31 ≤ p := by
    rw [hsupp] at hr; simp only [mem_insert,mem_singleton] at hr; omega
  obtain ⟨ulo,uhi⟩ := prefix_fourth_prime_window ht hsq h hs hsupp hu huR hux hx hx' hxy hyp pbig
  have yhi := (prefix_crossing_and_second_prime_lt ht hsq h hs hsupp ulo uhi hux hxy hyp).2
  have ee := prefix_large_exponent_eq_34 ht hsq h hs hsupp ulo uhi (by omega) hx' (by omega) (by omega) (by omega)
  have um : u ∈ t.primeFactors := by simp [hsupp]
  have up := Nat.prime_of_mem_primeFactors um
  have hodd := Nat.odd_iff.mp (up.odd_of_ne_two (by omega))
  have h3 := hs u um
  exact ⟨mem_prefixCandidates_iff.mpr ⟨ulo,uhi,up,by omega⟩, yhi, ee,
    not_thirteen_dvd_sigma_of_exponent_34 ht hsq h hs (by simp [hsupp]) ee⟩

/-- The specified perfect number gives the residual balance and a square residual factor. -/
theorem recurring_prefix_residual_data {t u x y p : ℕ}
    (hperfect : (5*(3^2*13^2*(61^4*t))).Perfect)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (hux : u < x) (hxy : x < y) (hyp : y < p) :
    t ≠ 0 ∧ IsSquare t ∧ ResidualBalance t := by
  have pm : p ∈ t.primeFactors := by simp [hsupp]
  have ht := (Nat.mem_primeFactors.mp pm).2.2
  have away {q : ℕ} (hq : q.Prime) (hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 61) : ¬q ∣ t := by
    intro hd
    have hm := Nat.mem_primeFactors.mpr ⟨hq,hd,ht⟩
    rw [hsupp] at hm; simp only [mem_insert,mem_singleton] at hm; omega
  have hodd : Odd t := Nat.odd_iff.mpr (by have := away Nat.prime_two (by simp); omega)
  have hpos : 0 < 3^2*13^2*(61^4*t) := by positivity
  have hNo : Odd (5*(3^2*13^2*(61^4*t))) := (by decide : Odd 5).mul
    ((by decide : Odd (3^2*13^2)).mul ((by decide : Odd (61^4)).mul hodd))
  have h5 : ¬5 ∣ 3^2*13^2*(61^4*t) := by
    have hh := away (by decide : Nat.Prime 5) (by simp)
    intro hd
    rcases (by decide : Nat.Prime 5).dvd_mul.mp hd with h | h
    · exact (by decide : ¬5 ∣ 3^2*13^2) h
    · exact hh (((by decide : Nat.Prime 5).dvd_mul.mp h).resolve_left (by decide))
  have hw := (FiveThirdsCofactor.weiner_iff hpos).mpr ⟨hNo,hperfect,h5⟩
  have hc : Nat.Coprime (3*13) (61^4*t) := (by decide : Nat.Coprime (3*13) (61^4)).mul_right
    ((Nat.prime_three.coprime_iff_not_dvd.mpr (away Nat.prime_three (by simp))).mul_left
      ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr (away (by decide) (by simp))))
  have hv := (FiveThirdsCofactor.cohen_iff hc).mp hw
  have hb := (FiveThirdsCofactor.sixty_one_fourth_iff (away (by decide : Nat.Prime 61) (by simp))).mp hv
  have hoddProd : Odd (131*21491*sigma 1 t) := hb.symm ▸ (by decide : Odd (13*61^3)).mul hodd
  have hsq : IsSquare t := (odd_sigma_iff_square_of_odd hodd).mp
    (hoddProd.of_dvd_nat (dvd_mul_left (sigma 1 t) (131*21491)))
  exact ⟨ht,hsq,hb⟩

/-- Direct specialization to a perfect number with the indicated fixed part.
The divisibility by 13 refers to the divisor sum of its largest component. -/
theorem recurring_prefix_of_perfect {t u x y p : ℕ}
    (hperfect : (5*(3^2*13^2*(61^4*t))).Perfect)
    (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u < x) (hxy : x < y) (hyp : y < p)
    (hx : 5000000000 ≤ x) (hx' : x < 25000000000) :
    u ∈ prefixCandidates ∧ y < 10^24 ∧ (5*(3^2*13^2*(61^4*t))).factorization p = 34 ∧
      ¬13 ∣ sigma 1 (p^34) := by

  obtain ⟨ht,hsq,hb⟩ := recurring_prefix_residual_data hperfect hsupp hu hux hxy hyp
  have hp := Nat.prime_of_mem_primeFactors (by simp [hsupp] : p ∈ t.primeFactors)
  obtain ⟨um,yhi,he,h13⟩ := recurring_prefix_exponent_and_bounds ht hsq hb hs hsupp hu huR hux hxy hyp hx hx'
  have hnf : ¬p ∣ 5*(3^2*13^2*61^4) := by
    simp only [hp.dvd_mul]
    intro h
    rcases h with h|((h|h)|h)
    all_goals have := Nat.le_of_dvd (by decide) h; omega
  have exp : (5*(3^2*13^2*(61^4*t))).factorization p = t.factorization p := by
    rw [show 5*(3^2*13^2*(61^4*t))=(5*(3^2*13^2*61^4))*t by ring,
      Nat.factorization_mul (by decide) ht,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnf,zero_add]
  exact ⟨um,yhi,exp.trans he,he ▸ h13⟩

end OddPerfect.FiveThirds
