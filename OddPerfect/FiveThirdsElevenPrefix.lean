module

public import OddPerfect.FiveThirdsCofactor
import OddPerfect.Order
import Mathlib.Tactic.NormNum.Prime

/-!
# The five-thirds prefix with exact components 3⁴ and 11⁴

BRANCH_MAP: ROOT (five-thirds).
Closure: A positive witness of the residual ratio 3267/3221 gives an odd
perfect number. The converse recovers precisely the five-thirds witnesses
whose 3-adic and 11-adic exponents are both four.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private abbrev fixedPrefix : ℕ := 3^4*11^4

private theorem prime11 : Nat.Prime 11 := by decide

private theorem prime3221 : Nat.Prime 3221 := by norm_num

private theorem cofactor_index {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t) :
    t.abundancyIndex = (3267 : ℚ)/3221 := by
  rw [Nat.abundancyIndex, ←sigma_one_apply, div_eq_div_iff (by positivity) (by decide)]
  exact_mod_cast (show sigma 1 t*3221=3267*t by simpa [Nat.mul_comm 3221] using h)

private theorem seventy_one_square_index : (3267 : ℚ)/3221 < (71^2 : ℕ).abundancyIndex := by
  rw [Nat.abundancyIndex, ←sigma_one_apply, sigma_one_apply_prime_pow (by decide : Nat.Prime 71)]
  norm_num [sum_range_succ]

private theorem initial_floor {t q : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (hq : q.Prime) (hd : q ∣ t) : 71 ≤ q := by
  have hmono := Nat.abundancyIndex_le_of_dvd ht.ne' hd
  have hsum : sigma 1 q = q+1 := by
    simpa [Finset.sum_range_succ,Nat.add_comm] using (sigma_one_apply_prime_pow (i:=1) hq)
  rw [cofactor_index ht h, Nat.abundancyIndex, ←sigma_one_apply, hsum] at hmono
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hn := (div_le_div_iff₀ hq' (by decide : (0:ℚ)<3221)).mp hmono
  norm_cast at hn
  omega

private theorem auto_coprime {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t) :
    Nat.Coprime (3^4*11^4) t := by
  have avoid {q : ℕ} (hq : q.Prime) (hl : q<71) : q.Coprime t :=
    hq.coprime_iff_not_dvd.mpr (fun hd => hl.not_ge (initial_floor ht h hq hd))
  exact ((avoid Nat.prime_three (by decide)).pow_left 4).mul_left ((avoid prime11 (by decide)).pow_left 4)

private theorem prefix_balance_iff {t : ℕ} (hc : Nat.Coprime (3^4*11^4) t) :
    3*sigma 1 (3^4*11^4*t)=5*(3^4*11^4*t) ↔ 3221*sigma 1 t=3267*t := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (11^4)),
    sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow prime11]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero]
  omega

/-- Every positive solution of the residual equation gives an odd perfect number. -/
theorem eleven_perfect_of_cofactor {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t) :
    Odd (5*(3^4*11^4*t)) ∧ (5*(3^4*11^4*t)).Perfect ∧ ¬5 ∣ 3^4*11^4*t :=
  (FiveThirdsCofactor.weiner_iff (by positivity)).mp ((prefix_balance_iff (auto_coprime ht h)).mpr h)

/-- A residual witness is an odd square, is coprime to the fixed prefix, and
has 3221 as a divisor. Every prime divisor is at least 73. -/
theorem eleven_cofactor_shape {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t) :
    Odd t ∧ IsSquare t ∧ Nat.Coprime (3^4*11^4) t ∧ 3221 ∣ t ∧
      ∀ p, p.Prime → p ∣ t → 73≤p := by
  have hc := auto_coprime ht h
  have ⟨ho,hs,_,_,_⟩ := FiveThirdsCofactor.witness_shape (by positivity) ((prefix_balance_iff hc).mpr h)
  have hpre : IsSquare fixedPrefix := ⟨3^2*11^2,by decide⟩
  have htSq : IsSquare t := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p hp
    have even := Nat.isSquare_iff_even_factorization.mp hs p hp
    rw [Nat.factorization_mul (by decide) ht.ne',Finsupp.add_apply] at even
    have ev1 := Nat.even_iff.mp even
    have ev2 := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hpre p hp)
    change (3^4*11^4 : ℕ).factorization p % 2 = 0 at ev2
    exact Nat.even_iff.mpr (by omega)
  have h3221 : 3221 ∣ t := (by decide : Nat.Coprime 3221 3267).dvd_of_dvd_mul_left
    (h ▸ dvd_mul_right 3221 _)
  refine ⟨(Nat.odd_mul.mp ho).2,htSq,hc,h3221,?_⟩
  intro p hp hd
  have hlo := initial_floor ht h hp hd
  have hne : p ≠ 71 := by
    rintro rfl
    have hsqdiv : 71^2 ∣ t := by
      obtain ⟨n,hn⟩ := htSq
      rw [hn] at hd ⊢
      have hn' := (hp.dvd_mul.mp hd).elim id id
      simpa [pow_two] using Nat.mul_dvd_mul hn' hn'
    have hmono := Nat.abundancyIndex_le_of_dvd ht.ne' hsqdiv
    rw [cofactor_index ht h] at hmono
    exact hmono.not_gt seventy_one_square_index
  have h72 : p ≠ 72 := by rintro rfl; exact (by decide : ¬ Nat.Prime 72) hp
  omega

/-- The residual equation is reversible without an additional coprimality
assumption when the selected components in the original witness are exact. -/
theorem eleven_prefix_exact_iff {d : ℕ} (hd : 0<d) :
    (3*sigma 1 d=5*d ∧ d.factorization 3=4 ∧ d.factorization 11=4) ↔
      ∃ t, d=3^4*11^4*t ∧ 3221*sigma 1 t=3267*t := by
  have base {p : ℕ} (hp : p.Prime) (h4 : p^4 ∣ fixedPrefix) (h5 : ¬p^5 ∣ fixedPrefix) :
      fixedPrefix.factorization p=4 := by
    rw [hp.pow_dvd_iff_le_factorization (by decide)] at h4 h5
    omega
  have e3 := base Nat.prime_three (by decide) (by decide)
  have e11 := base prime11 (by decide) (by decide)
  have addExp {t p : ℕ} (ht : 0<t) : (fixedPrefix*t).factorization p=fixedPrefix.factorization p+t.factorization p := by
    rw [Nat.factorization_mul (by decide) ht.ne',Finsupp.add_apply]
  constructor
  · rintro ⟨h,h3,h11⟩
    have hd3 := (Nat.prime_three.pow_dvd_iff_le_factorization hd.ne').mpr h3.ge
    have hd11 := (prime11.pow_dvd_iff_le_factorization hd.ne').mpr h11.ge
    obtain ⟨t,rfl⟩ := (by decide : Nat.Coprime (3^4) (11^4)).mul_dvd_of_dvd_of_dvd hd3 hd11
    have ht : 0<t := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hd
    rw [addExp ht,e3] at h3
    rw [addExp ht,e11] at h11
    have cop {q : ℕ} (hp : q.Prime) (hv : 4+t.factorization q=4) : q.Coprime t :=
      hp.coprime_iff_not_dvd.mpr (fun hq => by have := hp.factorization_pos_of_dvd ht.ne' hq; omega)
    exact ⟨t,rfl,(prefix_balance_iff (((cop Nat.prime_three h3).pow_left 4).mul_left
      ((cop prime11 h11).pow_left 4))).mp h⟩
  · rintro ⟨t,rfl,h⟩
    have ht : 0<t := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hd
    have hc := auto_coprime ht h
    have away {q : ℕ} (hp : q.Prime) (hq : q ∣ fixedPrefix) : t.factorization q=0 :=
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hq))
    refine ⟨(prefix_balance_iff hc).mpr h,?_,?_⟩
    · rw [addExp ht,e3,away Nat.prime_three (by decide),add_zero]
    · rw [addExp ht,e11,away prime11 (by decide),add_zero]

/-- The divisor sum at 3221 cannot have 5, 7, or 23 as an output, so its
component length is coprime to their product. -/
theorem eleven_3221_length_coprime {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t) :
    Nat.Coprime (t.factorization 3221+1) (5*7*23) := by
  obtain ⟨_,_,_,hd,hl⟩ := eleven_cofactor_shape ht h
  have hm := Nat.mem_primeFactors.mpr ⟨prime3221,hd,ht.ne'⟩
  have comp : sigma 1 (3221^t.factorization 3221) ∣ sigma 1 t := by
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht.ne']
    exact dvd_prod_of_mem _ hm
  have avoid {q : ℕ} (hq : q∈({5,7,23} : Finset ℕ)) : q.Coprime (t.factorization 3221+1) := by
    simp only [mem_insert,mem_singleton] at hq
    have qp : q.Prime := by rcases hq with rfl|rfl|rfl <;> decide
    have hsmall : q<73 := by omega
    have hnum : ¬q ∣ 3267 := by rcases hq with rfl|rfl|rfl <;> decide
    have hroot : ((3221:ℕ) : ZMod q) = 1 := by rcases hq with rfl|rfl|rfl <;> decide
    apply qp.coprime_iff_not_dvd.mpr
    intro hdiv
    have hqcomp : q ∣ sigma 1 (3221^t.factorization 3221) := by
      rwa [sigma_one_apply,dvd_sum_divisors_prime_pow_iff prime3221 qp,ite_eq_left hroot]
    have hqt := (qp.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right (hqcomp.trans comp) 3221)).resolve_left hnum
    exact hsmall.not_ge (hl q qp hqt)
  exact (((avoid (q:=5) (by decide)).mul_left (avoid (q:=7) (by decide))).mul_left
    (avoid (q:=23) (by decide))).symm

/-- The component at 3221 supplies neither target. All three copies of 3 and
both copies of 11 must occur in the divisor sum of its coprime complement. -/
theorem eleven_3221_external_supply {t : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t) :
    let e := t.factorization 3221
    let r := ordCompl[3221] t
    ¬3 ∣ sigma 1 (3221^e) ∧ ¬11 ∣ sigma 1 (3221^e) ∧
      (sigma 1 r).factorization 3=3 ∧ (sigma 1 r).factorization 11=2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e := t.factorization 3221
  let r := ordCompl[3221] t
  obtain ⟨_,sq,_,_,floor⟩ := eleven_cofactor_shape ht h
  have he := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp sq _ prime3221)
  have h5c := (eleven_3221_length_coprime ht h).symm.coprime_dvd_left (by decide : 5 ∣ 5*7*23)
  have h5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mp h5c
  have h3 : ¬3 ∣ sigma 1 (3221^e) := by
    rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff prime3221 Nat.prime_three,
      ite_eq_right (by decide : ((3221:ℕ) : ZMod 3) ≠ 1)]
    have ho : orderOf ((3221:ℕ) : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [ho]
    dsimp [e]; omega
  have h11 : ¬11 ∣ sigma 1 (3221^e) := by
    rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff prime3221 prime11,
      ite_eq_right (by decide : ((3221:ℕ) : ZMod 11) ≠ 1)]
    have ho : orderOf ((3221:ℕ) : ZMod 11) = 5 := orderOf_eq_prime (by decide) (by decide)
    rw [ho]
    exact h5
  have hspl : 3221^e*r=t := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hcp : Nat.Coprime (3221^e) r := (Nat.coprime_ordCompl prime3221 ht.ne').pow_left _
  have hmul : sigma 1 t=sigma 1 (3221^e)*sigma 1 r := by
    rw [←hspl,isMultiplicative_sigma.map_mul_of_coprime hcp]
  have hrpos : 0<r := Nat.ordCompl_pos _ ht.ne'
  have hv {q : ℕ} (qp : q.Prime) (hq : q<73) (hn : ¬q ∣ 3221)
      (hnc : ¬q ∣ sigma 1 (3221^e)) : (sigma 1 r).factorization q=(3267:ℕ).factorization q := by
    have hqt : ¬q ∣ t := fun hd => hq.not_ge (floor q qp hd)
    have heq := congrArg (fun n : ℕ => n.factorization q) h
    change (3221*sigma 1 t).factorization q=(3267*t).factorization q at heq
    rw [Nat.factorization_mul (by decide) (sigma_pos 1 _ ht.ne').ne',Finsupp.add_apply,
      Nat.factorization_mul (by decide) ht.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn,Nat.factorization_eq_zero_of_not_dvd hqt,
      zero_add,add_zero,hmul,Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero _ prime3221.ne_zero)).ne'
        (sigma_pos 1 _ hrpos.ne').ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnc,
      zero_add] at heq
    exact heq
  refine ⟨h3,h11,(hv Nat.prime_three (by decide) (by decide) h3).trans ?_,
    (hv prime11 (by decide) (by decide) h11).trans ?_⟩
  all_goals rw [show (3267:ℕ)=3^3*11^2 by decide,Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply,Nat.prime_three.factorization_pow,prime11.factorization_pow] <;> simp

end OddPerfect.FiveThirds
