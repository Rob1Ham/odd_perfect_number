module

public import OddPerfect.FiveThirdsLength53Support
public import OddPerfect.FiveThirdsJointSupply
import all OddPerfect.FiveThirdsFiftyTwo
import all OddPerfect.FiveThirdsJointSupply
import all OddPerfect.FiveThirdsLength53Support
import Mathlib.Tactic.Primality

/-!
# The supplier of 13 and its next prime

BRANCH_MAP: A1. Two distinct primes 14 modulo 39 are required, and 32189
cannot be the actual 13-supplier, excluding every two-residue witness with
fewer than two such primes or with no other possible supplier.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private abbrev forbidden : ℕ := 1785855179264911

private theorem forbidden_prime : Nat.Prime forbidden := by
  change Nat.Prime 1785855179264911
  primality (cert := .witnesses [
    .lucas {root := 15, primeFactors := [2,3,5,13,52561,87120029]},
    .lucas {root := 7, primeFactors := [2,3,5,73]},
    .lucas {root := 2, primeFactors := [2,21780007]},
    .lucas {root := 3, primeFactors := [2,3,1531,2371]}])
    [(by norm_num : Nat.Prime 1531), (by norm_num : Nat.Prime 2371)]

private theorem target_mem {v p q : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hp : p ∈ v.primeFactors) (hq : q.Prime) (cop : q.Coprime 65)
    (div : q ∣ sigma 1 (p^v.factorization p)) : q ∈ v.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hq, cop.dvd_of_dvd_mul_left
    (h ▸ dvd_mul_of_dvd_right (div.trans (component_divides hv hp)) 61), hv.ne'⟩

/-- Every length divisible by thirteen at 32189 would contribute an additional
prime one modulo three, regardless of the number of ordinary prime factors. -/
theorem cofactor_thirteen_not_dvd_length_32189 {v : ℕ}
    (hv : 0 < v) (h : 61*sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (hp : 32189 ∈ v.primeFactors) : ¬13 ∣ v.factorization 32189 + 1 := by
  intro length
  have prime := Nat.prime_of_mem_primeFactors hp
  have first : forbidden ∣ sigma 1 (32189^12) := by
    rw [sigma_one_apply_prime_pow prime]
    decide +kernel
  have member := target_mem hv h hp forbidden_prime (by decide)
    (first.trans (IndexComponent.sigma_dvd_of_length_dvd prime length))
  exact (by decide : forbidden ≠ 61) (hs _ member (by decide))

private theorem class_fourteen {v p : ℕ} (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (hp : p ∈ v.primeFactors) (h13 : p%13=1) : p%39=14 := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have h3 : p%3 ≠ 0 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h1 : p%3 ≠ 1 := by
    intro h
    have eq := hs p hp h
    omega
  omega

/-- Every prime power that contributes a factor of 13 forces a different prime
of order thirteen. Both primes are 14 modulo 39. -/
theorem cofactor_actual_thirteen_supplier_targets {v p : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (hp : p ∈ v.primeFactors) (source : 13 ∣ sigma 1 (p^v.factorization p)) :
    p ≠ 32189 ∧ p%39 = 14 ∧ 13 ∣ v.factorization p+1 ∧
    ∃ r ∈ v.primeFactors, r ≠ p ∧ r%39=14 ∧ orderOf (p : ZMod r)=13 ∧
      r ∣ sigma 1 (p^v.factorization p) := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have shape := cofactor_exponents_mod_six hv h hs hp
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ v.factorization p+1)
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ v.factorization p+1)
  have cop : Nat.Coprime 12 (v.factorization p+1) := (h2.mul_left h2).mul_left h3
  have one : (p : ZMod 13)=1 := by
    by_contra ne
    obtain ⟨pred,len⟩ := order_dvd_both prime (by decide : Nat.Prime 13) ne source
    have common := Nat.dvd_gcd pred len
    change _ ∣ Nat.gcd 12 (v.factorization p+1) at common
    rw [cop.gcd_eq_one] at common
    exact ne (orderOf_eq_one_iff.mp (Nat.dvd_one.mp common))
  have base := congrArg ZMod.val one
  rw [ZMod.val_natCast] at base
  have length := source
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff prime (by decide), ite_eq_left one] at length
  refine ⟨?_, class_fourteen hs hp base, length, ?_⟩
  · rintro rfl
    exact cofactor_thirteen_not_dvd_length_32189 hv h hs hp length
  obtain ⟨r,hr,ord,pred⟩ := exists_prime_order_prime_pow prime.one_lt
    (by decide : Nat.Prime 13) (by decide) 0
  simp only [zero_add, pow_one] at ord pred
  let : Fact r.Prime := ⟨hr⟩
  have nonid : (p : ZMod r) ≠ 1 := by intro eq; rw [eq,orderOf_one] at ord; omega
  have div : r ∣ sigma 1 (p^v.factorization p) := by
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff prime hr, ite_eq_right nonid, ord]
    exact length
  have rgt := hr.one_lt
  have r13 : r%13=1 := by omega
  have cop65 : r.Coprime 65 := hr.coprime_iff_not_dvd.mpr (by
    intro divides
    rcases hr.dvd_mul.mp (show r ∣ 5*13 from divides) with d5 | d13
    · have := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp d5
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 13)).mp d13
      omega)
  have member := target_mem hv h hp hr cop65 div
  refine ⟨r,member,?_,class_fourteen hs member r13,ord,div⟩
  rintro rfl
  rw [ZMod.natCast_self,orderOf_zero] at ord
  omega

/-- Exactly one component of a positive 65/61 cofactor supplies thirteen.
This count holds without a bound on support or on the number of split primes. -/
theorem cofactor_unique_thirteen_supplier {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v=65*v) :
    ∃! p : ℕ, p ∈ v.primeFactors ∧ 13 ∣ sigma 1 (p^v.factorization p) := by
  have div : 13 ∣ sigma 1 v := (by decide : Nat.Coprime 13 61).dvd_of_dvd_mul_left
    (h ▸ dvd_mul_of_dvd_left (by decide : 13 ∣ 65) v)
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hv.ne'] at div
  obtain ⟨p,hp,source⟩ := ((by decide : Nat.Prime 13).prime.dvd_finsetProd_iff _).mp div
  refine ⟨p, ⟨hp, source⟩, ?_⟩
  rintro q ⟨hq, other⟩
  by_contra ne
  have twice : 13*13 ∣ sigma 1 v := by
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hv.ne']
    change 13*13 ∣ ∏ a ∈ v.primeFactors, sigma 1 (a^v.factorization a)
    rw [← mul_prod_erase v.primeFactors _ hp]
    exact Nat.mul_dvd_mul source (other.trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨ne,hq⟩)))
  obtain ⟨k,hk⟩ : 13*13 ∣ 65*v := h ▸ dvd_mul_of_dvd_right twice 61
  have five : 13 ∣ 5*v := ⟨k, by omega⟩
  have cop := (FiveThirdsCofactor.cofactor_shape hv h).2.2.1.coprime_dvd_left
    (by decide : 13 ∣ 2*3*5*13)
  exact (by decide : Nat.Prime 13).coprime_iff_not_dvd.mp cop
    ((by decide : Nat.Coprime 13 5).dvd_of_dvd_mul_left five)

/-- The cofactor contains an actual source of 13 and its distinct order-thirteen target. -/
theorem cofactor_thirteen_supplier_targets {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) :
    ∃ p ∈ v.primeFactors, ∃ r ∈ v.primeFactors, p ≠ 32189 ∧ p%39=14 ∧
      13 ∣ v.factorization p+1 ∧ 13 ∣ sigma 1 (p^v.factorization p) ∧
      r ≠ p ∧ r%39=14 ∧ orderOf (p : ZMod r)=13 ∧ r ∣ sigma 1 (p^v.factorization p) := by
  obtain ⟨p,⟨hp,source⟩,_⟩ := cofactor_unique_thirteen_supplier hv h
  obtain ⟨other,base,len,r,hr,rest⟩ := cofactor_actual_thirteen_supplier_targets hv h hs hp source
  exact ⟨p,hp,r,hr,other,base,len,source,rest⟩

/-- Every positive two-residue 5/3 witness contains the source and target
with their original component exponent. -/
theorem five_thirds_thirteen_supplier_targets {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun q => q%3=1)).card ≤ 2) :
    ∃ p ∈ d.primeFactors, ∃ r ∈ d.primeFactors, p ≠ 32189 ∧ p%39=14 ∧
      13 ∣ d.factorization p+1 ∧ 13 ∣ sigma 1 (p^d.factorization p) ∧
      r ≠ p ∧ r%39=14 ∧ orderOf (p : ZMod r)=13 ∧ r ∣ sigma 1 (p^d.factorization p) := by
  obtain ⟨v,decomp,hv,bal,hs,_⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  obtain ⟨p,pm,r,rm,ne,base,len,source,diff,cls,ord,target⟩ := cofactor_thirteen_supplier_targets hv bal hs
  have transfer {q : ℕ} (hq : q ∈ v.primeFactors) : q ∈ d.primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      decomp ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _, hd.ne'⟩
  have cop := (FiveThirdsCofactor.cofactor_shape hv bal).2.2.1
  have fixed := (cop.pow_left 2).coprime_dvd_left (by decide : 3^2*13^2 ∣ (2*3*5*13)^2)
  have exp := cofactor_exponent decomp hv ((Nat.prime_of_mem_primeFactors pm).coprime_iff_not_dvd.mp
    (fixed.coprime_dvd_right (Nat.dvd_of_mem_primeFactors pm)).symm)
  exact ⟨p,transfer pm,r,transfer rm,ne,base,exp ▸ len,exp ▸ source,diff,cls,ord,exp ▸ target⟩

/-- A two-residue witness needs at least two distinct prime divisors 14 modulo 39. -/
theorem five_thirds_two_primes_fourteen_mod_thirty_nine {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d=5*d) (hc : (d.primeFactors.filter (fun q => q%3=1)).card ≤ 2) :
    2 ≤ (d.primeFactors.filter (fun q => q%39=14)).card := by
  obtain ⟨p,hp,r,hr,_,pc,_,_,ne,rc,_,_⟩ := five_thirds_thirteen_supplier_targets hd h hc
  have sub : ({p,r} : Finset ℕ) ⊆ d.primeFactors.filter (fun q => q%39=14) :=
    insert_subset (mem_filter.mpr ⟨hp,pc⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hr,rc⟩))
  simpa [ne.symm] using card_le_card sub

/-- No length at 32189 in a two-residue witness is a multiple of thirteen. -/
theorem five_thirds_thirteen_not_dvd_length_32189 {d : ℕ}
    (hd : 0 < d) (h : 3*sigma 1 d=5*d) (hc : (d.primeFactors.filter (fun q => q%3=1)).card ≤ 2) :
    ¬13 ∣ d.factorization 32189 + 1 := by
  obtain ⟨v,decomp,hv,bal,hs,_⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  rw [cofactor_exponent decomp hv (by decide : ¬32189 ∣ 3^2*13^2)]
  by_cases divides : 32189 ∣ v
  · exact cofactor_thirteen_not_dvd_length_32189 hv bal hs
      (Nat.mem_primeFactors.mpr ⟨by norm_num,divides,hv.ne'⟩)
  · rw [Nat.factorization_eq_zero_of_not_dvd divides]
    decide

end OddPerfect.FiveThirds
