module

public import OddPerfect.FiveThirdsTwentyThreeOrderBlocks
public import OddPerfect.CyclotomicOrders
import all OddPerfect.FiveThirdsTwentyThreeExponent
import all OddPerfect.FiveThirdsFiftyTwo
import all OddPerfect.FiveThirdsTwelveFixedHeight

/-!
# A support bound from all the exponent-length divisors at 23

BRANCH_MAP: A1. Each nontrivial divisor of the length uses a cofactor
prime with that exact order at base 23. Prime-power orders each need a
second distinct prime, excluding shapes whose combined count exceeds
the available cofactor primes at any support size.
-/

public section
namespace OddPerfect.FiveThirds.TwentyThreeOrders
open Finset ArithmeticFunction

private theorem ordinary_of_order {q m : ℕ} (floor : 31 ≤ m)
    (ord : orderOf (23 : ZMod q)=m) : q ≠ 5 ∧ q ≠ 13 ∧ q ≠ 61 ∧ q ≠ 23 := by
  have avoid {u : ℕ} (hu : 0<u) (low : u<m) (ret : (23 : ZMod q)^u=1) : False := by
    have rel := orderOf_dvd_of_pow_eq_one ret
    rw [ord] at rel
    exact low.not_ge (Nat.le_of_dvd hu rel)
  refine ⟨?_,?_,?_,?_⟩
  · intro eq; subst q; exact avoid (u:=4) (by decide) (by omega) (by decide : (23:ZMod 5)^4=1)
  · intro eq; subst q; exact avoid (u:=6) (by decide) (by omega) (by decide : (23:ZMod 13)^6=1)
  · intro eq; subst q; exact avoid (u:=20) (by decide) (by omega) (by decide : (23:ZMod 61)^20=1)
  · intro eq; subst q
    let : Fact (Nat.Prime 23) := ⟨by decide⟩
    rw [show (23 : ZMod 23)=0 by decide, orderOf_zero] at ord
    omega

private theorem one_of_mixed {v m : ℕ} (hv : 0<v) (h : 61*sigma 1 v=65*v)
    (m23 : 23 ∈ v.primeFactors) (floor : 31≤m) (mixed : ¬IsPrimePow m)
    (len : m∣v.factorization 23+1) :
    ∃ q ∈ (v.primeFactors.erase 23).erase 61, orderOf (23 : ZMod q)=m := by
  obtain ⟨q,prime,ord,_⟩ := exists_prime_order_mixed (by decide : 3≤23) (by omega : 1<m) mixed
  simp only [Nat.cast_ofNat] at ord
  obtain ⟨n5,n13,n61,n23⟩ := ordinary_of_order floor ord
  have cop : ¬q∣65 := by
    intro divides
    rcases prime.dvd_mul.mp (show q∣5*13 from divides) with d5 | d13
    · exact n5 ((Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 5)).mp d5)
    · exact n13 ((Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 13)).mp d13)
  have ne : (23 : ZMod q)≠1 := by intro eq; rw [eq,orderOf_one] at ord; omega
  have comp : q ∣ sigma 1 (23^v.factorization 23) := by
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff (by decide : Nat.Prime 23) prime]
    simpa only [Nat.cast_ofNat,ite_eq_right ne,ord] using! len
  have qv := (prime.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right (comp.trans (component_divides hv m23)) 61)).resolve_left cop
  exact ⟨q,mem_erase.mpr ⟨n61,mem_erase.mpr ⟨n23,Nat.mem_primeFactors.mpr ⟨prime,qv,hv.ne'⟩⟩⟩,ord⟩


/-- Count one prime for each nonunit divisor of the length and a second
prime for each of these divisors which is a prime power. -/
theorem cofactor_order_count {v : ℕ} (hv : 0<v) (h : 61*sigma 1 v=65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (m23 : 23∈v.primeFactors) :
    let orders := (v.factorization 23+1).divisors.erase 1
    orders.card + (orders.filter IsPrimePow).card + 2 ≤ v.primeFactors.card := by
  classical
  let S := (v.factorization 23+1).divisors.erase 1
  let P := (v.primeFactors.erase 23).erase 61
  let f := fun q : ℕ => orderOf (23 : ZMod q)
  have row (m : ℕ) (mem : m∈S) :
      1 + (if IsPrimePow m then 1 else 0) ≤ (P.filter (fun q => f q=m)).card := by
    obtain ⟨ne,divisor⟩ := mem_erase.mp mem
    have len := Nat.dvd_of_mem_divisors divisor
    obtain ⟨l,pl,dl⟩ := Nat.exists_prime_and_dvd ne
    have floor := TwentyThreeExponent.cofactor_length hv h hs m23 pl (dl.trans len)
    have lower := Nat.le_of_dvd (Nat.pos_of_mem_divisors divisor) dl
    by_cases pp : IsPrimePow m
    · obtain ⟨p,k,pr,rfl⟩ := (isPrimePow_iff_pow_succ m).mp pp
      have pprime := Nat.prime_iff.mpr pr
      have pbig := TwentyThreeExponent.cofactor_length hv h hs m23 pprime
        ((dvd_pow_self p (by omega : k+1 ≠ 0)).trans len)
      obtain ⟨q,qv,r,rv,distinct,q61,r61,qo,ro⟩ := two_of_power hv h hs m23 pprime pbig k len
      have q23 := (ordinary_of_order (by omega) qo).2.2.2
      have r23 := (ordinary_of_order (by omega) ro).2.2.2
      rw [ite_eq_left pp]
      exact one_lt_card_iff.mpr ⟨q,r,mem_filter.mpr ⟨mem_erase.mpr ⟨q61,mem_erase.mpr ⟨q23,qv⟩⟩,qo⟩,
        mem_filter.mpr ⟨mem_erase.mpr ⟨r61,mem_erase.mpr ⟨r23,rv⟩⟩,ro⟩,distinct⟩
    · obtain ⟨q,memq,ord⟩ := one_of_mixed hv h m23 (by omega) pp len
      rw [ite_eq_right pp]
      exact Finset.card_pos.mpr ⟨q,mem_filter.mpr ⟨memq,ord⟩⟩
  have summed := sum_le_sum row
  rw [sum_add_distrib,Finset.sum_boole, sum_card_fiberwise_eq_card_filter] at summed
  have bound : S.card + (S.filter IsPrimePow).card ≤ P.card := by
    calc
      _ ≤ (P.filter (fun q => f q∈S)).card := by simpa using summed
      _ ≤ P.card := card_le_card (filter_subset _ P)
  have m61 := TwentyThreeExponent.mem61 hv h
  have in61 : 61 ∈ v.primeFactors.erase 23 := mem_erase.mpr ⟨by decide,m61⟩
  have size := congrArg (·+1) (card_erase_add_one in61)
  have size' := card_erase_add_one m23
  dsimp only [P] at bound
  change S.card + (S.filter IsPrimePow).card + 2 ≤ _
  omega

/-- In the original five-thirds equation, each prime-power divisor of the
length at 23 requires another prime beyond the distinct nonunit orders. -/
theorem witness_order_count {d : ℕ} (hd : 0<d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (d23 : 23 ∣ d) :
    let orders := (d.factorization 23+1).divisors.erase 1
    orders.card + (orders.filter IsPrimePow).card + 5 ≤ (5*d).primeFactors.card := by
  obtain ⟨v,dec,hv,bal,hs,_⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have m23 : 23 ∈ v.primeFactors := by
    rw [dec] at d23
    exact Nat.mem_primeFactors.mpr ⟨by decide,((by decide : Nat.Prime 23).dvd_mul.mp d23).resolve_left
      (by decide),hv.ne'⟩
  have e23 : d.factorization 23=v.factorization 23 := by
    rw [dec,Nat.factorization_mul (by decide) hv.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬23 ∣ 3^2*13^2),zero_add]
  rw [e23, ← cofactor_support_card_add_three hv bal dec]
  have count := cofactor_order_count hv bal hs m23
  dsimp only at count ⊢
  omega

/-- Opening just 23 and 61 gives a uniform upper bound on the exponent
length at 23 across the twelve-prime branch. -/
theorem cofactor_length_upper {v : ℕ} (hv : 0<v) (h : 61*sigma 1 v=65*v)
    (small : v.primeFactors.card≤9) (m23 : 23∈v.primeFactors) :
    v.factorization 23+1 ≤ 149561 := by
  let B : Finset ℕ := {23,61}
  have sub : B ⊆ v.primeFactors :=
    insert_subset m23 (singleton_subset_iff.mpr (TwentyThreeExponent.mem61 hv h))
  have card : B.card = 2 := by decide
  have height := cofactor_height_from_chosen_primes_of_card_le
    (m:=9) (C:=61) (P:=1403) (k:=16) hv h (by decide) small B sub (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by rw [card]; omega)
  exact TwelveFixedHeight.length_from_height hv h m23 height (by decide +kernel)

end OddPerfect.FiveThirds.TwentyThreeOrders
