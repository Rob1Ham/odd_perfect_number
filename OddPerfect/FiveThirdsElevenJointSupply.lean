module

public import OddPerfect.FiveThirdsElevenTwoLarge
public import OddPerfect.FiveThirdsElevenLengthEleven
import OddPerfect.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Simultaneous supply when only one prime away from 3221 has a large exponent

BRANCH_MAP: FIVE_THIRDS_ELEVEN_FOURTHS.
Closure: An odd valuation at a prime two modulo three, other than 3221,
in the two selected component sums excludes the candidate. The remaining
square components contribute zero to every such valuation.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem pr3221 : Nat.Prime 3221 := by norm_num
private theorem pr11 : Nat.Prime 11 := by decide
private theorem pr761 : Nat.Prime 761 := by norm_num
private instance : Fact (Nat.Prime 761) := ⟨pr761⟩
private abbrev comp (t p : ℕ) : ℕ := sigma 1 (p^t.factorization p)

/-- No prime two modulo three divides the divisor sum of a prime square. -/
theorem two_mod_three_not_dvd_square_sigma {r p : ℕ} (hr : r.Prime) (h3 : r%3=2) (hp : p.Prime) :
    ¬r ∣ sigma 1 (p^2) := by
  let : Fact r.Prime := ⟨hr⟩
  intro hd
  rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff hp hr] at hd
  by_cases hz : (p : ZMod r)=1
  · rw [ite_eq_left hz] at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hd
    omega
  · rw [ite_eq_right hz] at hd
    have ho := ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left
      (fun ho => hz (orderOf_eq_one_iff.mp ho))
    have hn : (p : ZMod r) ≠ 0 := by
      intro he; rw [he,orderOf_zero] at ho; contradiction
    have hg := ZMod.orderOf_dvd_card_sub_one hn
    rw [ho] at hg
    have := hr.one_lt
    omega

private theorem comp_pos {t p : ℕ} (hp : p.Prime) : 0<comp t p :=
  sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)

private theorem two_components {t a r : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (ha : a∈t.primeFactors) (hne : a≠3221)
    (hall : ∀ p∈t.primeFactors, p≠3221 → p≠a → t.factorization p=2)
    (hr : r.Prime) (h3 : r%3=2) :
    (sigma 1 t).factorization r=(comp t a*comp t 3221).factorization r := by
  have h3221 := (eleven_cofactor_shape ht h).2.2.2.1
  have hm := Nat.mem_primeFactors.mpr ⟨pr3221,h3221,ht.ne'⟩
  let w (p : ℕ) := (comp t p).factorization r
  have hsub : ({a,3221}:Finset ℕ) ⊆ t.primeFactors := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  have hsum : (∑ p ∈ ({a,3221}:Finset ℕ), w p) = ∑ p ∈ t.primeFactors, w p := by
    apply sum_subset hsub
    intro p hp hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    unfold w comp
    rw [hall p hp hn.2 hn.1]
    exact Nat.factorization_eq_zero_of_not_dvd (two_mod_three_not_dvd_square_sigma hr h3
      (Nat.prime_of_mem_primeFactors hp))
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht.ne']
  change (∏ p ∈ t.primeFactors,comp t p).factorization r=_
  rw [Nat.factorization_prod_apply (fun p hpm => (comp_pos (t:=t) (Nat.prime_of_mem_primeFactors hpm)).ne'),
    Nat.factorization_mul (comp_pos (t:=t) (Nat.prime_of_mem_primeFactors ha)).ne'
      (comp_pos (t:=t) pr3221).ne', Finsupp.add_apply]
  change (∑ p ∈ t.primeFactors, w p)=w a+w 3221
  rw [←hsum,sum_pair hne]

private theorem total_valuation {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t) (r : ℕ) :
    (3221:ℕ).factorization r + (sigma 1 t).factorization r =
    (3267:ℕ).factorization r + t.factorization r := by
  have hv := congrArg (fun n : ℕ => n.factorization r) h
  simpa only [Nat.factorization_mul (by decide : 3221≠0) (sigma_pos 1 _ ht.ne').ne',
    Nat.factorization_mul (by decide : 3267≠0) ht.ne',Finsupp.add_apply] using hv

private theorem coeff_11 : (3267:ℕ).factorization 11=2 := by
  rw [show (3267:ℕ)=3^3*11^2 by decide, Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
    Nat.prime_three.factorization_pow,pr11.factorization_pow]
  simp

private theorem coeff_other {r : ℕ} (hr : r.Prime) (h3 : r%3=2) (h11 : r≠11) :
    (3267:ℕ).factorization r=0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [show (3267:ℕ)=3^3*11^2 by decide]
  intro hd
  rcases hr.dvd_mul.mp hd with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h)
    omega
  · exact h11 ((Nat.prime_dvd_prime_iff_eq hr pr11).mp (hr.dvd_of_dvd_pow h))

/-- All valuation at r is accounted for by the two named components; at
every r two modulo three except 3221 the product valuation must be even. -/
theorem eleven_unique_high_product_even {t a r : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (ha : a∈t.primeFactors) (hne : a≠3221)
    (hall : ∀ p∈t.primeFactors, p≠3221 → p≠a → t.factorization p=2)
    (hr : r.Prime) (h3 : r%3=2) (hr3221 : r≠3221) :
    Even ((sigma 1 (a^t.factorization a)*sigma 1 (3221^t.factorization 3221)).factorization r) := by
  rw [←two_components ht h ha hne hall hr h3]
  have he := total_valuation ht h r
  have hnd : ¬r ∣ 3221 := fun hd => hr3221 ((Nat.prime_dvd_prime_iff_eq hr pr3221).mp hd)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd,zero_add] at he
  rw [he]
  apply Even.add _ (Nat.isSquare_iff_even_factorization.mp (eleven_cofactor_shape ht h).2.1 r hr)
  by_cases hr11 : r=11
  · subst r; rw [coeff_11]; decide
  · rw [coeff_other hr h3 hr11]; decide

/-- The only possible large component away from 3221 must supply exactly two
copies of 11 and all but one copy of the exponent at 3221. That exponent is at least 12. -/
theorem eleven_unique_high_exact_supply {t a : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (ha : a∈t.primeFactors) (hne : a≠3221)
    (hall : ∀ p∈t.primeFactors, p≠3221 → p≠a → t.factorization p=2) :
    (sigma 1 (a^t.factorization a)).factorization 11=2 ∧
    (sigma 1 (a^t.factorization a)).factorization 3221+1=t.factorization 3221 ∧
    12≤t.factorization 3221 := by
  obtain ⟨_,hsq,_,hd,floor⟩ := eleven_cofactor_shape ht h
  have hap := Nat.prime_of_mem_primeFactors ha
  have split (r : ℕ) (hr : r.Prime) (h3 : r%3=2) := two_components ht h ha hne hall hr h3
  have h11 := split 11 pr11 (by decide)
  have h3221 := split 3221 pr3221 (by decide)
  have hpos1 := (comp_pos (t:=t) hap).ne'
  have hpos2 := (comp_pos (t:=t) pr3221).ne'
  rw [Nat.factorization_mul hpos1 hpos2,Finsupp.add_apply] at h11 h3221
  have n11 := (eleven_3221_external_supply ht h).2.1
  rw [Nat.factorization_eq_zero_of_not_dvd n11,add_zero] at h11
  let : Fact (Nat.Prime 3221) := ⟨pr3221⟩
  have nself : ¬ 3221 ∣ comp t 3221 := by
    rw [comp,sigma_one_apply,dvd_sum_divisors_prime_pow_iff pr3221 pr3221,
      ite_eq_right (show ((3221:ℕ) : ZMod 3221) ≠ 1 by rw [ZMod.natCast_self]; exact zero_ne_one), ZMod.natCast_self,orderOf_zero,zero_dvd_iff]
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd nself,add_zero] at h3221
  have v11 := total_valuation ht h 11
  have v3221 := total_valuation ht h 3221
  have t11 : ¬ 11∣t := fun d => (by decide : ¬73≤11) (floor 11 pr11 d)
  rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬11∣3221),zero_add,coeff_11,
    Nat.factorization_eq_zero_of_not_dvd t11,add_zero,h11] at v11
  rw [pr3221.factorization_self, coeff_other pr3221 (by decide) (by decide),zero_add,h3221] at v3221
  refine ⟨v11, by simpa [Nat.add_comm] using v3221, ?_⟩
  have only (p : ℕ) (hm : p∈t.primeFactors) (hn : p≠3221) (hh : 4≤t.factorization p) : p=a := by
    by_contra hne
    have := hall p hm hn hne
    omega
  have n3 : ¬3∣t.factorization 3221+1 := fun h3 =>
    eleven_single_large_excluded ht h3 ⟨a,only⟩ h
  have n11' : ¬11∣t.factorization 3221+1 := fun h11 =>
    eleven_single_six_excluded_of_eleven_dvd_length ht h11 ⟨a,fun p hm hn he => only p hm hn (by omega)⟩ h
  have hc := (eleven_3221_length_coprime ht h).symm
  have n5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mp (hc.coprime_dvd_left (by decide : 5 ∣ 5*7*23))
  have n7 := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mp (hc.coprime_dvd_left (by decide : 7 ∣ 5*7*23))
  have hpos := pr3221.factorization_pos_of_dvd ht.ne' hd
  have hev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq 3221 pr3221)
  by_contra! hlt
  have check : ∀ j : Fin 12, 0<j.val → j.val%2=0 →
      3 ∣ j.val+1 ∨ 5 ∣ j.val+1 ∨ 7 ∣ j.val+1 ∨ 11 ∣ j.val+1 := by decide
  rcases check ⟨_,hlt⟩ hpos hev with hh|hh|hh|hh
  · exact n3 hh
  · exact n5 hh
  · exact n7 hh
  · exact n11' hh

/-- Both required supplies occur in a single component. -/
theorem eleven_unique_high_joint_dvd {t a : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (ha : a∈t.primeFactors) (hne : a≠3221)
    (hall : ∀ p∈t.primeFactors, p≠3221 → p≠a → t.factorization p=2) :
    121*3221^(t.factorization 3221-1) ∣ sigma 1 (a^t.factorization a) := by
  obtain ⟨h11,h3221,_⟩ := eleven_unique_high_exact_supply ht h ha hne hall
  have hpos := (comp_pos (t:=t) (Nat.prime_of_mem_primeFactors ha)).ne'
  have hd11 := (pr11.pow_dvd_iff_le_factorization hpos).mpr h11.ge
  have hd3221 := (pr3221.pow_dvd_iff_le_factorization hpos).mpr
    (show t.factorization 3221-1 ≤ (sigma 1 (a^t.factorization a)).factorization 3221 by omega)
  exact ((by decide : Nat.Coprime 121 3221).pow_right _).mul_dvd_of_dvd_of_dvd hd11 hd3221

/-- A whole residue class of quartic suppliers fails parity at 761 for every
admissible exponent at 3221. -/
theorem eleven_unique_quartic_avoids_761_residue {t a : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t) (ha : a∈t.primeFactors) (hne : a≠3221)
    (hall : ∀ p∈t.primeFactors, p≠3221 → p≠a → t.factorization p=2)
    (hex : t.factorization a=4) : a%579121≠567874 := by
  intro hmod
  have hp := pr761
  have hap := Nat.prime_of_mem_primeFactors ha
  have hpar := eleven_unique_high_product_even ht h ha hne hall hp (by decide) (by decide)
  rw [Nat.factorization_mul (comp_pos (t:=t) hap).ne' (comp_pos (t:=t) pr3221).ne',
    Finsupp.add_apply] at hpar
  change Even ((sigma 1 (a^t.factorization a)).factorization 761+(comp t 3221).factorization 761) at hpar
  rw [hex] at hpar
  have he := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp (eleven_cofactor_shape ht h).2.1 3221 pr3221)
  have hno : ¬761 ∣ comp t 3221 := by
    intro hd
    rw [comp,sigma_one_apply,dvd_sum_divisors_prime_pow_iff pr3221 hp,
      ite_eq_right (by decide : ((3221:ℕ) : ZMod 761) ≠ 1)] at hd
    have hc2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ t.factorization 3221+1)
    have hc8 : Nat.Coprime 8 (t.factorization 3221+1) := (hc2.mul_left hc2).mul_left hc2
    have hg : orderOf ((3221:ℕ) : ZMod 761) ∣ 8*95 :=
      ZMod.orderOf_dvd_card_sub_one (by decide : ((3221:ℕ) : ZMod 761) ≠ 0)
    have h95 := (hc8.coprime_dvd_right hd).symm.dvd_of_dvd_mul_left hg
    exact (by decide +kernel : ¬((3221:ℕ) : ZMod 761)^95=1) (orderOf_dvd_iff_pow_eq_one.mp h95)
  rw [Nat.factorization_eq_zero_of_not_dvd hno,add_zero] at hpar
  have hr : a ≡ 567874 [MOD 579121] := hmod
  have hval : sigma 1 (a^4) ≡ 400286 [MOD 579121] := by
    rw [sigma_one_apply_prime_pow hap]
    have hh := ((((Nat.ModEq.refl (n:=579121) 1).add hr).add (hr.pow 2)).add (hr.pow 3)).add (hr.pow 4)
    have num : 1+567874+567874^2+567874^3+567874^4 ≡ 400286 [MOD 579121] := by decide +kernel
    simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] using hh.trans num
  have hsmall : sigma 1 (a^4) % 761 = 0 := hval.of_dvd (by decide : 761∣579121)
  have hbig : sigma 1 (a^4) % 579121 = 400286 := hval
  have hpos := sigma_pos 1 _ (pow_ne_zero 4 hap.ne_zero)
  have h1 := hp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mod_eq_zero hsmall)
  have h2 : ¬ 2≤(sigma 1 (a^4)).factorization 761 := by
    rw [← hp.pow_dvd_iff_le_factorization hpos.ne']
    intro hh
    have hzero := Nat.mod_eq_zero_of_dvd hh
    change sigma 1 (a^4) % 579121 = 0 at hzero
    omega
  have := Nat.even_iff.mp hpar
  omega

end OddPerfect.FiveThirds
