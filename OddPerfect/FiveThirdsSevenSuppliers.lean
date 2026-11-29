module

public import OddPerfect.FiveThirdsLength53Count
public import OddPerfect.FiveThirdsFiftyTwoCapacity
import OddPerfect.Order

/-!
# A lifted order-five supplier in every eleven-prime candidate

BRANCH_MAP: A1.
Closure: Exclude every two-residue 5/3 witness with at most eleven primes in
5d and no actual nonidentity order-five supplier with 61^12 dividing p^5−1,
regardless of the length at 61.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- The primes 3, 5 and 13 appear separately from every prime in v. -/
theorem cofactor_support_card_add_three {v d : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (decomp : d = 3^2*13^2*v) :
    v.primeFactors.card + 3 = (5*d).primeFactors.card := by
  have cop := (FiveThirdsCofactor.cofactor_shape hv h).2.2.1
  have dis := ((cop.pow_left 2).coprime_dvd_left
    (by decide : 5*(3^2*13^2) ∣ (2*3*5*13)^2)).disjoint_primeFactors
  rw [decomp, ← Nat.mul_assoc 5, Nat.primeFactors_mul (by decide) hv.ne',
    card_union_of_disjoint dis]
  have base : (5*(3^2*13^2):ℕ).primeFactors.card = 3 := by
    rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
      (by decide : Nat.Prime 5).primeFactors, Nat.prime_three.primeFactors,
      (by decide : Nat.Prime 13).primeFactors]
    decide
  omega

private theorem outside_card_add_four_le {v d : ℕ} (decomp : d = 3^2*13^2*v)
    (hv : 0 < v) (h : 61 * sigma 1 v = 65*v) :
    (fiftyTwoOutside v).card + 4 ≤ (5*d).primeFactors.card := by
  have d61 := (FiveThirdsCofactor.cofactor_shape hv h).2.2.2
  have total := cofactor_support_card_add_three hv h decomp
  have sub : fiftyTwoOutside v ⊆ v.primeFactors.erase 61 := by
    intro p hp
    obtain ⟨mem,other⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun eq => other (by simp [eq]),mem⟩
  have mem61 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 61),d61,hv.ne'⟩
  have room := card_le_card sub
  rw [card_erase_of_mem mem61] at room
  have pos := card_pos.mpr ⟨61,mem61⟩
  omega

/-- Transfer an actual lifted root from the cofactor back to its prime power
in the original 5/3 witness. Its order and divisor-sum contribution are exact. -/
theorem cofactor_supplier_in_witness {v d p k : ℕ} (hv : 0 < v)
    (balance : 61 * sigma 1 v = 65*v) (decomp : d = 3^2*13^2*v)
    (hpv : p ∈ v.primeFactors) (nonidentity : ¬61 ∣ p-1) (length : 5 ∣ v.factorization p+1)
    (root : 61^(k+1) ∣ p^5-1) :
    p ∈ d.primeFactors ∧ ¬61 ∣ p-1 ∧ 5 ∣ d.factorization p+1 ∧ 61^(k+1) ∣ p^5-1 ∧
      orderOf (p : ZMod 61) = 5 ∧ 61 ∣ sigma 1 (p^d.factorization p) := by
  have prime := Nat.prime_of_mem_primeFactors hpv
  have pv := Nat.dvd_of_mem_primeFactors hpv
  have hd : d ≠ 0 := decomp ▸ mul_ne_zero (by decide) hv.ne'
  have pd : p ∣ d := decomp ▸ dvd_mul_of_dvd_right pv _
  have cop := (FiveThirdsCofactor.cofactor_shape hv balance).2.2.1
  have fixed := (cop.pow_left 2).coprime_dvd_left (by decide : 3^2*13^2 ∣ (2*3*5*13)^2)
  have exp : d.factorization p = v.factorization p := by
    rw [decomp, Nat.factorization_mul (by decide) hv.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (prime.coprime_iff_not_dvd.mp
        (fixed.coprime_dvd_right pv).symm), zero_add]
  have len : 5 ∣ d.factorization p+1 := exp.symm ▸ length
  have ne : (p : ZMod 61) ≠ 1 := by
    intro eq
    have mod := (ZMod.natCast_eq_natCast_iff p 1 61).mp (by simpa using eq)
    exact nonidentity ((Nat.modEq_iff_dvd' prime.one_lt.le).mp mod.symm)
  have div := (dvd_pow_self 61 (Nat.succ_ne_zero k)).trans root
  have mod := ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ prime.pos)).mpr div).symm
  have power : (p : ZMod 61)^5 = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (p^5) 1 61).mpr mod
  have order := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp (orderOf_dvd_iff_pow_eq_one.mpr power)).resolve_left
    (fun eq => ne (orderOf_eq_one_iff.mp eq))
  refine ⟨Nat.mem_primeFactors.mpr ⟨prime,pd,hd⟩,nonidentity,len,root,order,?_⟩
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff prime (by decide), ite_eq_right ne, order]
  exact len

/-- For any two-residue witness with at most eleven primes in 5d, a prime
of d has exact order five modulo 61 and contributes 61 through its own
divisor sum. Its fifth power is one modulo 61^12. -/
theorem five_thirds_order_five_supplier_of_card_le_eleven {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) :
    ∃ p ∈ d.primeFactors, ¬61 ∣ p-1 ∧ 5 ∣ d.factorization p+1 ∧ 61^12 ∣ p^5-1 ∧
      orderOf (p : ZMod 61) = 5 ∧ 61 ∣ sigma 1 (p^d.factorization p) := by
  obtain ⟨v,decomp,hv,balance,residues,e61⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have floor := five_thirds_sixty_one_ge_eighty_two_of_card_le_eleven hd h hc small
  have slots := outside_card_add_four_le decomp hv balance
  obtain ⟨p,hp,nonidentity,length,root⟩ := high_supplier_of_capacity (m := 7) (b := 11)
    hv balance residues (by omega) (by decide) (by omega)
  exact ⟨p,cofactor_supplier_in_witness hv balance decomp (mem_filter.mp hp).1 nonidentity length root⟩

end OddPerfect.FiveThirds
