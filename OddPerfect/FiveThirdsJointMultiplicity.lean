module

public import OddPerfect.FiveThirdsJointSupply
public import OddPerfect.FiveThirdsSuppliers

/-!
# Multiple copies of 61 from the common supplier

BRANCH_MAP: A1. Closure: rule out shared-supply patterns for unbounded
support whenever the actual cofactor has insufficient eligible targets.

If the unique supplier of 13 is also one modulo 61, every copy of 61 it
supplies contributes a power of 61 to its length. Distinct divisors of that
length force distinct primes by the primitive-divisor theorem. Suppliers
of order five modulo 61 obey a different valuation formula.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private abbrev fixed : ℕ := 5*3^2*13^2*61^4

private theorem prime_dvd_fixed {p : ℕ} (hp : p.Prime) (h : p ∣ fixed) :
    p=5 ∨ p=3 ∨ p=13 ∨ p=61 := by
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h)))
    · exact .inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h))))
  · exact .inr (.inr (.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h))))

/-- Every length divisor with a factor of 13 or 61 has a target in the
residual cofactor, since none of the removed primes can be such a target. -/
private theorem target_in_residual {u p : ℕ} (hu : u ≠ 0) (hbal : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3 = 2) (hp : p ∈ u.primeFactors) (hp61 : p%61 = 1)
    {n : ℕ} (hn : 1<n) (hlen : n ∣ u.factorization p + 1) (hfactor : 13 ∣ n ∨ 61 ∣ n) :
    ∃ q ∈ u.primeFactors.erase p, orderOf (p : ZMod q) = n ∧ n ∣ q-1 := by
  have h61 : ¬61 ∣ u := fun hd => by
    have := hs 61 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hu⟩)
    omega
  have hc := (FiveThirdsCofactor.sixty_one_fourth_iff h61).mpr hbal
  obtain ⟨ho,hperf,_⟩ := FiveThirdsCofactor.perfect_of_cofactor (by positivity) hc
  have hrearr : 5*(3^2*13^2*(61^4*u)) = fixed*u := by dsimp [fixed]; ring
  rw [hrearr] at ho hperf
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hnd : ¬p ∣ fixed := by intro h; have := prime_dvd_fixed hprime h; omega
  have hexp : (fixed*u).factorization p = u.factorization p := by
    rw [Nat.factorization_mul (by decide) hu, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
  obtain ⟨q,hq,hor,hpred⟩ := exists_forced_order_of_length hperf ho hprime hexp hn hlen
  obtain ⟨hne, hqu⟩ := mem_erase.mp hq
  have hqprime := Nat.prime_of_mem_primeFactors hqu
  have hqnd : ¬q ∣ fixed := by
    intro h
    have hqfixed := prime_dvd_fixed hqprime h
    rcases hfactor with h13 | h61
    · have := h13.trans hpred; omega
    · have := h61.trans hpred; omega
  have hd := (hqprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hqu)).resolve_left hqnd
  exact ⟨q, mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨hqprime, hd, hu⟩⟩, hor, hpred⟩

private theorem class39 (q : ℕ) (h3 : q%3=2) (h13 : q%13=1) : q%39=14 := by omega

private theorem residue_of_pred (q : ℕ) (hq : 1<q) (h13 : 13 ∣ q-1) : q%13=1 := by omega

set_option maxHeartbeats 500000 in
/-- Let w be the number of copies of 61 supplied by a component which
supplies 13 and is one modulo 61. Including its base there are at least
w+2 residual primes in class 14 modulo 39 and 2w+2 residual primes overall. -/
theorem joint_supplier_residue_one_multiplicity {u p : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (hbal : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3 = 2)
    (hp : p ∈ u.primeFactors) (h13 : 13 ∣ sigma 1 (p^u.factorization p)) (hp61 : p%61 = 1) :
    let w := (sigma 1 (p^u.factorization p)).factorization 61
    w+2 ≤ (u.primeFactors.filter (fun q => q%39=14)).card ∧ 2*w+2 ≤ u.primeFactors.card := by
  classical
  let w := (sigma 1 (p^u.factorization p)).factorization 61
  let C := u.primeFactors.filter (fun q => q%39=14)
  let T := u.primeFactors.erase p
  let TC := C.erase p
  let A := (range (w+1)).image (fun i : ℕ => 13*61^i)
  let B := (range w).image (fun i : ℕ => 61^(i+1))
  let ord (q : ℕ) := orderOf (p : ZMod q)
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hlte : w = (u.factorization p+1).factorization 61 :=
    sigma_factorization_of_dvd_pred (a := u.factorization p) (by decide : Nat.Prime 61) (by decide) hprime
      ((Nat.modEq_iff_dvd' hprime.one_le).mp (show p ≡ 1 [MOD 61] from hp61).symm)
  have h61len : 61^w ∣ u.factorization p+1 := ((by decide : Nat.Prime 61).pow_dvd_iff_le_factorization
    (Nat.succ_ne_zero _)).mpr hlte.le
  obtain ⟨hres,h13len⟩ := (residual_supplier_lengths hu hsq hbal hs hp).1 h13
  have hlen : 13*61^w ∣ u.factorization p+1 :=
    ((by decide : Nat.Coprime 13 61).pow_right w).mul_dvd_of_dvd_of_dvd h13len h61len
  have hpC : p ∈ C := mem_filter.mpr ⟨hp,class39 p (hs p hp) hres⟩
  have hiA : Function.Injective (fun i : ℕ => 13*61^i) := fun i j hij =>
    Nat.pow_right_injective (by decide : 2 ≤ 61) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13) hij)
  have hiB : Function.Injective (fun i : ℕ => 61^(i+1)) := fun i j hij =>
    Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 61) hij)
  have hA : A ⊆ TC.image ord := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have hiw : i ≤ w := by have := mem_range.mp hi; omega
    have hdiv := (Nat.mul_dvd_mul_left 13 (pow_dvd_pow 61 hiw)).trans hlen
    have hn1 : 1 < 13*61^i := lt_of_lt_of_le (by decide : 1 < 13)
      (Nat.le_mul_of_pos_right 13 (pow_pos (by decide : 0 < (61:ℕ)) _))
    obtain ⟨q,hq,ho,hpred⟩ := target_in_residual hu hbal hs hp hp61 hn1 hdiv
      (.inl (dvd_mul_right 13 _))
    have hqu := mem_of_mem_erase hq
    have hq3 := hs q hqu
    have hq13 : 13 ∣ q-1 := (dvd_mul_right 13 _).trans hpred
    have hq14 := class39 q hq3 (residue_of_pred q (Nat.prime_of_mem_primeFactors hqu).one_lt hq13)
    exact mem_image.mpr ⟨q,mem_erase.mpr ⟨(mem_erase.mp hq).1,mem_filter.mpr ⟨hqu,hq14⟩⟩,ho⟩
  have hB : B ⊆ T.image ord := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have hiw : i+1 ≤ w := mem_range.mp hi
    have hdiv := (pow_dvd_pow 61 hiw).trans h61len
    have hn1 : 1 < (61:ℕ)^(i+1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)
    obtain ⟨q,hq,ho,_⟩ := target_in_residual hu hbal hs hp hp61 hn1 hdiv
      (.inr (dvd_pow_self _ (Nat.succ_ne_zero _)))
    exact mem_image.mpr ⟨q,hq,ho⟩
  have hcardA : A.card = w+1 := by simp [A, card_image_of_injective _ hiA]
  have hcardB : B.card = w := by simp [B, card_image_of_injective _ hiB]
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro n ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    have hd : 13 ∣ (61:ℕ)^(j+1) := hj ▸ dvd_mul_right 13 _
    exact (by decide : ¬13 ∣ 61) ((by decide : Nat.Prime 13).dvd_of_dvd_pow hd)
  have hall : A ∪ B ⊆ T.image ord := by
    apply union_subset _ hB
    exact hA.trans (image_subset_image (erase_subset_erase p (filter_subset _ _)))
  have hgapA := (card_le_card hA).trans card_image_le
  have hgap := (card_le_card hall).trans card_image_le
  rw [card_union_of_disjoint hdis,hcardA,hcardB] at hgap
  rw [hcardA] at hgapA
  have htc : TC.card+1 = C.card := card_erase_add_one hpC
  have ht : T.card+1 = u.primeFactors.card := card_erase_add_one hp
  change w+2 ≤ C.card ∧ 2*w+2 ≤ u.primeFactors.card
  omega

end OddPerfect.FiveThirds
