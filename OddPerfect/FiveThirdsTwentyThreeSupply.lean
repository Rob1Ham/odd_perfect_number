module

public import OddPerfect.FiveThirdsTwentyThreeOrderCount
public import OddPerfect.FiveThirdsPrefixValuations
import all OddPerfect.FiveThirdsTwelveFixedHeight
import all OddPerfect.FiveThirdsTwentyThreeExponent

/-!
# Nonidentity order-eleven suppliers of 23

BRANCH_MAP: A1. The seven possible sources outside 23 and 61 cannot supply
the required copies of 23 from their lengths and simple lifts alone. This
excludes twelve-prime witnesses with 23 that lack an actual order-eleven
supplier whose eleventh power is one modulo 529.
-/

public section
namespace OddPerfect.FiveThirds.TwentyThreeSupply
open ArithmeticFunction Finset

private theorem length_copies_le {v p : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (small : v.primeFactors.card ≤ 9)
    (m23 : 23 ∈ v.primeFactors) (mem : p ∈ v.primeFactors) :
    (v.factorization p+1).factorization 23 ≤ 3 := by
  let B : Finset ℕ := {23,61}
  have sub : B ⊆ v.primeFactors :=
    insert_subset m23 (singleton_subset_iff.mpr (TwentyThreeExponent.mem61 hv h))
  have card : B.card = 2 := by decide
  have height := cofactor_height_from_chosen_primes_of_card_le
    (m:=9) (C:=61) (P:=1403) (k:=16) hv h (by decide) small B sub (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by rw [card]; omega)
  have lo : 23≤p := by
    by_cases n23 : p=23
    · omega
    by_cases n61 : p=61
    · omega
    exact (by decide : 23≤401).trans (TwentyThreeExponent.cofactor_floor hv h hs m23 mem n23 n61)
  have upper := TwelveFixedHeight.length_from_height hv h mem height
    (lt_of_lt_of_le (by decide +kernel : (1170*1403)^65536 < 18*(23:ℕ)^(2*149561))
      (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left lo _)))
  by_contra! many
  have divides := ((by decide : Nat.Prime 23).pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr many
  have := Nat.le_of_dvd (Nat.succ_pos _) divides
  norm_num at this
  omega

private theorem outside_sum {v : ℕ} (hv : 0<v) (h : 61*sigma 1 v=65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (m23 : 23 ∈ v.primeFactors) :
    ∑ p ∈ (v.primeFactors.erase 23).erase 61, (sigma 1 (p^v.factorization p)).factorization 23 =
      v.factorization 23 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have eq := congrArg (fun n : ℕ => n.factorization 23) h
  change (61 * sigma 1 v).factorization 23 = (65*v).factorization 23 at eq
  rw [Nat.factorization_mul (by decide : (61:ℕ) ≠ 0) (sigma_pos 1 v hv.ne').ne',
    Nat.factorization_mul (by decide : (65:ℕ) ≠ 0) hv.ne', Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬23 ∣ 61),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬23 ∣ 65), zero_add, zero_add] at eq
  rw [← eq, (isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hv.ne']
  change _ = (∏ p ∈ v.primeFactors, sigma 1 (p^v.factorization p)).factorization 23
  rw [Nat.factorization_prod_apply (fun p hp => (sigma_pos 1 _
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne')]
  have zero23 : ¬ 23 ∣ sigma 1 (23^v.factorization 23) := by
    rw [Nat.dvd_iff_mod_eq_zero, sigma_prime_pow_mod_self (by decide : Nat.Prime 23)]
    decide
  have m61 := TwentyThreeExponent.mem61 hv h
  have rem := cofactor_exponents_mod_six hv h hs m61
  have zero61 : ¬ 23 ∣ sigma 1 (61^v.factorization 61) := by
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff (by decide : Nat.Prime 61) (by decide : Nat.Prime 23),
      ite_eq_right (by decide : ((61:ℕ):ZMod 23)≠1)]
    intro divides
    have odd : Odd (v.factorization 61+1) := Nat.odd_iff.mpr (by omega)
    have oddOrd := odd.of_dvd_nat divides
    have divides11 := oddOrd.coprime_two_right.dvd_of_dvd_mul_left
      (show orderOf ((61:ℕ):ZMod 23) ∣ 2*11 from ZMod.orderOf_dvd_card_sub_one (by decide))
    exact (by decide : ((61:ℕ):ZMod 23)^11 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp divides11)
  have a := sum_erase_add _ (fun p : ℕ => (sigma 1 (p^v.factorization p)).factorization 23) m23
  have b := sum_erase_add _ (fun p : ℕ => (sigma 1 (p^v.factorization p)).factorization 23)
    (mem_erase.mpr ⟨(by decide : (61:ℕ)≠23),m61⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd zero23, add_zero] at a
  rw [Nat.factorization_eq_zero_of_not_dvd zero61, add_zero] at b
  exact b.trans a

private theorem order_of_heavy {p e k : ℕ} (hp : p.Prime) (even : Even e)
    (length : (e+1).factorization 23 ≤ 3)
    (heavy : k+3 < (sigma 1 (p^e)).factorization 23) :
    orderOf (p : ZMod 23)=11 ∧ 11 ∣ e+1 ∧ 23^(k+1) ∣ p^11-1 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have pos := prefix_component_weight_le hp (by decide : Nat.Prime 23) (by decide) (a:=11) (by decide) even
  have notOne : p%23≠1 := by intro eq; rw [ite_eq_left eq,zero_add] at pos; omega
  rw [ite_eq_right notOne] at pos
  have gt : 1<p^11 := one_lt_pow₀ hp.one_lt (by decide)
  have root : 23^(k+1) ∣ p^11-1 := ((by decide : Nat.Prime 23).pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have nonid : (p : ZMod 23) ≠ 1 := by
    intro eq
    have val := congrArg ZMod.val eq
    rw [ZMod.val_natCast, ZMod.val_one'' (by decide : 23≠1)] at val
    exact notOne val
  have mod23 := (dvd_pow_self 23 (Nat.succ_ne_zero k)).trans root
  have congr := ((Nat.modEq_iff_dvd' gt.le).mpr mod23).symm
  have powone : (p : ZMod 23)^11=1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr congr
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have ord := orderOf_eq_prime powone nonid
  have hit := (by decide : Nat.Prime 23).dvd_iff_one_le_factorization
    (sigma_pos 1 (p^e) (pow_ne_zero e hp.ne_zero)).ne'
  have dlen : 23 ∣ sigma 1 (p^e) := hit.mpr (by omega)
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp (by decide : Nat.Prime 23),
    ite_eq_right nonid,ord] at dlen
  exact ⟨ord,dlen,root⟩

/-- When the required valuation exceeds the capacity of seven sources at
a given lift, a nonidentity eleventh root at the next power is compulsory. -/
theorem cofactor_supplier {v k : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (small : v.primeFactors.card ≤ 9)
    (m23 : 23 ∈ v.primeFactors) (demand : 7*(k+3) < v.factorization 23) :
    ∃ p ∈ (v.primeFactors.erase 23).erase 61,
      orderOf (p : ZMod 23)=11 ∧ 11 ∣ v.factorization p+1 ∧ 23^(k+1) ∣ p^11-1 := by
  classical
  let S := (v.primeFactors.erase 23).erase 61
  let W := fun p : ℕ => (sigma 1 (p^v.factorization p)).factorization 23
  have total : ∑ p ∈ S, W p = v.factorization 23 := outside_sum hv h hs m23
  have card : S.card ≤ 7 := by
    dsimp [S]
    rw [card_erase_of_mem (mem_erase.mpr ⟨by decide, TwentyThreeExponent.mem61 hv h⟩),card_erase_of_mem m23]
    omega
  obtain ⟨p,pm,heavy⟩ : ∃ p ∈ S, k+3 < W p := by
    by_contra! low
    have bound := sum_le_card_nsmul S W (k+3) low
    rw [total, Nat.nsmul_eq_mul] at bound
    exact demand.not_ge (bound.trans (Nat.mul_le_mul_right _ card))
  have mem := mem_of_mem_erase (mem_of_mem_erase pm)
  have rem := cofactor_exponents_mod_six hv h hs mem
  exact ⟨p,pm,order_of_heavy (Nat.prime_of_mem_primeFactors mem) (Nat.even_iff.mpr (by omega))
    (length_copies_le hv h hs small m23 mem) heavy⟩

/-- Every two-residue twelve-prime witness divisible by 23 has an actual
supplier of 23 with order eleven and eleventh power one modulo 529. -/
theorem witness_supplier {d : ℕ} (hd : 0<d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (count : (5*d).primeFactors.card ≤ 12) (d23 : 23 ∣ d) :
    ∃ p ∈ d.primeFactors, orderOf (p : ZMod 23)=11 ∧
      11 ∣ d.factorization p+1 ∧ 529 ∣ p^11-1 := by
  obtain ⟨v,dec,hv,bal,hs,_⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have card := cofactor_support_card_add_three hv bal dec
  have m23 : 23 ∈ v.primeFactors := by
    rw [dec] at d23
    exact Nat.mem_primeFactors.mpr ⟨by decide,((by decide : Nat.Prime 23).dvd_mul.mp d23).resolve_left
      (by decide),hv.ne'⟩
  have cop := (FiveThirdsCofactor.cofactor_shape hv bal).2.2.1
  have transfer (p : ℕ) (mem : p∈v.primeFactors) : d.factorization p=v.factorization p := by
    have none : ¬p ∣ 3^2*13^2 := by
      have cc := ((cop.pow_left 2).coprime_dvd_left
        (by decide : 3^2*13^2 ∣ (2*3*5*13)^2)).disjoint_primeFactors
      intro hit
      exact Finset.disjoint_left.mp cc (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors mem,hit,by decide⟩) mem
    rw [dec,Nat.factorization_mul (by decide) hv.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd none,zero_add]
  have floor := (TwentyThreeExponent.witness_exponents hd h hc d23).2.1
  rw [transfer 23 m23] at floor
  obtain ⟨p,pm,ord,len,root⟩ := cofactor_supplier (k:=1) hv bal hs (by omega) m23 (by omega)
  have mem := mem_of_mem_erase (mem_of_mem_erase pm)
  refine ⟨p,Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors mem,
    dec ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors mem) _,hd.ne'⟩,ord,?_,root⟩
  rwa [transfer p mem]

end OddPerfect.FiveThirds.TwentyThreeSupply
