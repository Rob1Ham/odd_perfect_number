module

public import OddPerfect.FiveThirdsTwentyThreeSupply
import all OddPerfect.FiveThirdsTwentyThreeSupply
import all OddPerfect.FiveThirdsTwentyThreeExponent
import all OddPerfect.FiveThirdsTwelveFixedHeight
import all OddPerfect.FiveThirdsFiftyTwo
import Mathlib.Tactic.Primality

/-!
# A supplier of 23 at thirteen distinct primes

BRANCH_MAP: A1. The mandatory order-eleven supplier modulo 529 rules out
thirteen-prime two-residue witnesses containing 23 in which all actual
order-eleven suppliers have lift at most one.
-/

public section
namespace OddPerfect.FiveThirds.ThirteenTwentyThreeSupply
open ArithmeticFunction Finset

private theorem ordinary_length {v p : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (small : v.primeFactors.card ≤ 10)
    (m23 : 23 ∈ v.primeFactors) (mem : p ∈ (v.primeFactors.erase 23).erase 61) :
    v.factorization p+1 ≤ 524288 := by
  let B : Finset ℕ := {23,61}
  have sub : B ⊆ v.primeFactors :=
    insert_subset m23 (singleton_subset_iff.mpr (TwentyThreeExponent.mem61 hv h))
  have card : B.card = 2 := by decide
  have height := cofactor_height_from_chosen_primes_of_card_le
    (m:=10) (C:=61) (P:=1403) (k:=18) hv h (by decide) small B sub (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by rw [card]; omega)
  have member := mem_of_mem_erase (mem_of_mem_erase mem)
  have floor := TwentyThreeExponent.cofactor_floor hv h hs m23 member
    (ne_of_mem_erase (mem_of_mem_erase mem)) (ne_of_mem_erase mem)
  apply TwelveFixedHeight.length_from_height hv h member
    ((Nat.mul_le_mul_right v (by decide : 1170≤1300)).trans height)
  calc
    (1300*1403)^262144 < (401^4)^262144 :=
      Nat.pow_lt_pow_left (by decide) (by decide)
    _ = 401^(2*524288) := by rw [← pow_mul]
    _ ≤ p^(2*524288) := Nat.pow_le_pow_left floor _
    _ ≤ 18*p^(2*524288) := Nat.le_mul_of_pos_left _ (by decide)

private theorem supplier_of_five_copies {p e : ℕ} (hp : p.Prime) (even : Even e)
    (length : e+1 ≤ 524288) (heavy : 4 < (sigma 1 (p^e)).factorization 23) :
    orderOf (p : ZMod 23)=11 ∧ 11 ∣ e+1 ∧ 529 ∣ p^11-1 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have prime : Nat.Prime 23 := by decide
  have copies : (e+1).factorization 23 ≤ 4 := by
    by_contra! over
    have d : 23^5 ∣ e+1 := (prime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero e)).mpr over
    have := Nat.le_of_dvd (Nat.succ_pos e) d
    norm_num at this
    omega
  have bound := prefix_component_weight_le hp prime (by decide) (a:=11) (by decide) even
  have notOne : p%23≠1 := by intro eq; rw [ite_eq_left eq,zero_add] at bound; omega
  have nonid : (p : ZMod 23) ≠ 1 := by
    intro eq
    have val := congrArg ZMod.val eq
    rw [ZMod.val_natCast, ZMod.val_one'' (by decide : 23≠1)] at val
    exact notOne val
  have divides := (prime.dvd_iff_one_le_factorization
    (sigma_pos 1 (p^e) (pow_ne_zero e hp.ne_zero)).ne').mpr (by omega)
  rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff hp prime,ite_eq_right nonid] at divides
  have nz : (p : ZMod 23) ≠ 0 := by
    intro eq
    rw [eq,orderOf_zero,zero_dvd_iff] at divides
    omega
  have d11 := (even.add_one.of_dvd_nat divides).coprime_two_right.dvd_of_dvd_mul_left
    (show orderOf (p : ZMod 23) ∣ 2*11 from ZMod.orderOf_dvd_card_sub_one nz)
  have ord := ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp d11).resolve_left
    (fun eq => nonid (orderOf_eq_one_iff.mp eq))
  rw [ord] at divides
  apply TwentyThreeSupply.order_of_heavy (k:=1) hp even _ heavy
  by_contra! over
  have d : 23^4 ∣ e+1 := (prime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero e)).mpr over
  have both := (by decide : (11:ℕ).Coprime (23^4)).mul_dvd_of_dvd_of_dvd divides d
  have := Nat.le_of_dvd (Nat.succ_pos e) both
  norm_num at this
  omega

private abbrev inactive : ℕ := 40888990028603

private theorem inactive_prime : inactive.Prime := by
  change Nat.Prime 40888990028603
  primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2,31,41,311,51721421]},
    .lucas {root := 2, primeFactors := [2,5,19,131,1039]},
    .lucas {root := 3, primeFactors := [2,3,173]}])

private theorem inactive_mem {v : ℕ} (hv : 0<v) (h : 61*sigma 1 v=65*v)
    (m23 : 23 ∈ v.primeFactors) (e30 : v.factorization 23=30) :
    inactive ∈ (v.primeFactors.erase 23).erase 61 := by
  have divides : inactive ∣ sigma 1 (23^v.factorization 23) := by
    rw [e30,sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
    decide +kernel
  have all := divides.trans (component_divides hv m23)
  have d := (by decide : inactive.Coprime 65).dvd_of_dvd_mul_left
    (h ▸ dvd_mul_of_dvd_right all 61)
  exact mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr
    ⟨inactive_prime,d,hv.ne'⟩⟩⟩

private theorem inactive_weight {e : ℕ} (even : Even e) :
    (sigma 1 (inactive^e)).factorization 23=0 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff inactive_prime (by decide : Nat.Prime 23),
    ite_eq_right (by decide : (inactive:ZMod 23) ≠ 1)]
  intro divides
  have h11 := (even.add_one.of_dvd_nat divides).coprime_two_right.dvd_of_dvd_mul_left
    (show orderOf (inactive:ZMod 23) ∣ 2*11 from ZMod.orderOf_dvd_card_sub_one (by decide))
  exact (by decide : (inactive:ZMod 23)^11 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h11)

/-- Among the at most eight ordinary cofactor primes, some actual component
supplies 23 at order eleven with a nontrivial lift modulo 529. -/
theorem cofactor_supplier {v : ℕ} (hv : 0<v) (h : 61*sigma 1 v=65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (small : v.primeFactors.card ≤ 10)
    (m23 : 23 ∈ v.primeFactors) (floor : 30 ≤ v.factorization 23) :
    ∃ p ∈ (v.primeFactors.erase 23).erase 61, orderOf (p : ZMod 23)=11 ∧
      11 ∣ v.factorization p+1 ∧ 529 ∣ p^11-1 := by
  classical
  let S := (v.primeFactors.erase 23).erase 61
  let W := fun p : ℕ => (sigma 1 (p^v.factorization p)).factorization 23
  have total : ∑ p ∈ S, W p = v.factorization 23 := TwentyThreeSupply.outside_sum hv h hs m23
  have card : S.card ≤ 8 := by
    dsimp [S]
    rw [card_erase_of_mem (mem_erase.mpr ⟨by decide,TwentyThreeExponent.mem61 hv h⟩),card_erase_of_mem m23]
    omega
  have even (p : ℕ) (pm : p ∈ S) : Even (v.factorization p) := by
    have rem := cofactor_exponents_mod_six hv h hs (mem_of_mem_erase (mem_of_mem_erase pm))
    exact Nat.even_iff.mpr (by omega)
  obtain ⟨p,pm,heavy⟩ : ∃ p ∈ S, 4 < W p := by
    by_contra! low
    have initial := sum_le_card_nsmul S W 4 low
    rw [total, Nat.nsmul_eq_mul] at initial
    have rem := cofactor_exponents_mod_six hv h hs m23
    have exp : v.factorization 23=30 := by omega
    have member : inactive ∈ S := inactive_mem hv h m23 exp
    have zero : W inactive = 0 := inactive_weight (even inactive member)
    have removed := sum_erase_add S W member
    rw [zero,add_zero,total] at removed
    have last := sum_le_card_nsmul (S.erase inactive) W 4
      (fun q qm => low q (mem_of_mem_erase qm))
    rw [removed,Nat.nsmul_eq_mul,card_erase_of_mem member] at last
    omega
  exact ⟨p,pm,supplier_of_five_copies
    (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase pm))) (even p pm)
    (ordinary_length hv h hs small m23 pm) heavy⟩

/-- At most thirteen distinct primes in 5d force an order-eleven supplier
of 23 whose eleventh power is one modulo 529. -/
theorem witness_supplier {d : ℕ} (hd : 0<d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (count : (5*d).primeFactors.card ≤ 13) (d23 : 23 ∣ d) :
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
  obtain ⟨p,pm,ord,len,root⟩ := cofactor_supplier hv bal hs (by omega) m23 floor
  have mem := mem_of_mem_erase (mem_of_mem_erase pm)
  refine ⟨p,Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors mem,
    dec ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors mem) _,hd.ne'⟩,ord,?_,root⟩
  rwa [transfer p mem]

end OddPerfect.FiveThirds.ThirteenTwentyThreeSupply
