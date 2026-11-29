module

public import OddPerfect.FiveThirdsSevenSuppliers
public import OddPerfect.FiveThirdsLengthsThrough101
import all OddPerfect.FiveThirdsPrefixValuations
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# A small prime outside the potential suppliers of 61

BRANCH_MAP: A1.
Closure: Exclude all two-residue-prime witnesses with at most eleven distinct
prime divisors of 5d and no actual order-five supplier lifting modulo 61^18.
An outside prime below 131 is needed for the cofactor's abundancy. It does
not supply 61 and cannot receive a primitive divisor of order a power of 61.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- Reserving a prime above a billion leaves too little abundancy unless
some prime other than 61 lies below 131. -/
private theorem small_base_of_large_prime {v Q : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (small : v.primeFactors.card ≤ 8)
    (hQ : Q ∈ v.primeFactors) (large : 10^9 < Q) :
    ∃ a ∈ v.primeFactors.erase 61, a < 131 := by
  let f := fun p => componentAbundancy p (v.factorization p)
  let S := v.primeFactors.erase 61
  let R := S.erase Q
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv h).2.2.2, hv.ne'⟩
  have hQS : Q ∈ S := mem_erase.mpr ⟨by omega, hQ⟩
  have card : R.card ≤ 6 := by
    have a := card_erase_add_one h61
    have b := card_erase_add_one hQS
    change S.card + 1 = _ at a
    change R.card + 1 = _ at b
    omega
  have eqn := OddPerfect.Toth.sigma_ratio_product hv
  have ratio : (sigma 1 v : ℚ)/v = 65/61 := by
    apply (div_eq_div_iff (by exact_mod_cast hv.ne') (by norm_num)).mpr
    exact_mod_cast (show sigma 1 v * 61 = 65*v by simpa [Nat.mul_comm 61] using h)
  rw [ratio] at eqn
  change (65/61 : ℚ) = v.primeFactors.prod f at eqn
  rw [← mul_prod_erase _ f h61] at eqn
  change (65/61 : ℚ) = f 61 * S.prod f at eqn
  rw [← mul_prod_erase _ f hQS] at eqn
  change (65/61 : ℚ) = f 61 * (f Q * R.prod f) at eqn
  have ceil {p} (hp : p ∈ v.primeFactors) : f p ≤ primeAbundancyLimit p := by
    have gt := (Nat.prime_of_mem_primeFactors hp).one_lt
    simpa [f, primeAbundancyLimit, Nat.cast_sub gt.le] using
      (componentAbundancy_lt_limit gt _).le
  have pos (p) : 0 ≤ f p := zero_le_one.trans (one_le_componentAbundancy _ _)
  have upperQ := (ceil hQ).trans (primeAbundancyLimit_antitone (by decide) large.le)
  by_contra! lower
  have subset : R ⊆ v.primeFactors := (erase_subset Q S).trans (erase_subset 61 _)
  have upper : R.prod f ≤ (primeAbundancyLimit 131)^6 := calc
    _ ≤ ∏ _p ∈ R, primeAbundancyLimit 131 := by
      apply prod_le_prod₀ (fun p _ => pos p)
      intro p hp
      exact (ceil (subset hp)).trans
        (primeAbundancyLimit_antitone (by decide) (lower p (mem_erase.mp hp).2))
    _ = _ ^ R.card := by simp
    _ ≤ _ := pow_le_pow_right₀ (by norm_num [primeAbundancyLimit] : 1 ≤ primeAbundancyLimit 131) card
  have rest := prod_nonneg (s := R) (f := f) (fun p _ => pos p)
  have hprod := mul_le_mul (ceil h61)
    (mul_le_mul upperQ upper rest ((pos Q).trans upperQ))
    (mul_nonneg (pos Q) rest) ((pos 61).trans (ceil h61))
  exact (by norm_num [primeAbundancyLimit] : primeAbundancyLimit 61 * (primeAbundancyLimit (10^9) *
    primeAbundancyLimit 131 ^ 6) < 65/61).not_ge (eqn.le.trans hprod)

/-- Count against the full cofactor support, including any small prime already
removed when forming the potential-supplier set. -/
theorem six_potential_suppliers_of_large_prime {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (small : v.primeFactors.card ≤ 8) (big : ∃ Q ∈ v.primeFactors, 10^9 < Q) :
    (sixtyOnePotentialSuppliers v).card ≤ 6 := by
  obtain ⟨Q,hQ,large⟩ := big
  obtain ⟨a,ha,lt⟩ := small_base_of_large_prime hv h small hQ large
  obtain ⟨away,mem⟩ := mem_erase.mp ha
  have tests : ∀ p : Fin 131, p.val.Prime → p.val%3 ≠ 1 →
      (¬61 ∣ p.val-1) ∧ ¬61 ∣ p.val^5-1 := by decide +kernel
  obtain ⟨noId,noRoot⟩ := tests ⟨a,lt⟩ (Nat.prime_of_mem_primeFactors mem)
    (fun eq => away (hs a mem eq))
  have sub : sixtyOnePotentialSuppliers v ⊆ (v.primeFactors.erase 61).erase a := by
    intro p hp
    obtain ⟨hout, active⟩ := mem_filter.mp hp
    obtain ⟨hpv, hn⟩ := mem_filter.mp hout
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨fun eq => hn (by simp [eq]), hpv⟩⟩
    rintro rfl
    tauto
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv h).2.2.2, hv.ne'⟩
  have hel := card_le_card sub
  have ca := card_erase_add_one ha
  have cb := card_erase_add_one h61
  omega

private theorem eighteenth_root_orbit :
    orbitCertificate (61^18) 158893243550176929999364616793 5 2 (10^32)
      (fun z => decide (z%6=5)) = true := by decide +kernel

/-- Among the five root classes modulo 61^18, no representative in the
interval [2, 10^32] is five modulo six. -/
theorem eighteenth_fifth_root_size_of_five_mod_six {p : ℕ} (hp : 1 < p)
    (residue : p%6=5) (root : 61^18 ∣ p^5-1) : 10^32 < p := by
  let := ZMod.isCyclic_units_of_prime_pow 61 (by decide) (by decide) 18
  by_contra! small
  exact exclude_root (by decide) (by decide) hp hp small (fun z => decide (z%6=5))
    (decide_eq_true residue) eighteenth_root_orbit root

/-- Under the eleven-prime bound, a nonidentity supplier of 61 lifts to the
eighteenth power and has exponent length divisible by five in the witness. -/
theorem five_thirds_large_eighteenth_lift_of_card_le_eleven {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) :
    ∃ p ∈ d.primeFactors, 10^32 < p ∧ ¬61 ∣ p-1 ∧ 5 ∣ d.factorization p+1 ∧ 61^18 ∣ p^5-1 ∧
      orderOf (p : ZMod 61) = 5 ∧ 61 ∣ sigma 1 (p^d.factorization p) := by
  obtain ⟨v,decomp,hv,balance,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have high := five_thirds_sixty_one_ge_one_hundred_six_of_card_le_eleven hd h hc small
  have card := cofactor_support_card_add_three hv balance decomp
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv balance).2.2.2, hv.ne'⟩
  have outside : fiftyTwoOutside v ⊆ v.primeFactors.erase 61 := by
    intro p hp
    obtain ⟨hpv, hn⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun eq => hn (by simp [eq]), hpv⟩
  have room := card_le_card outside
  have removed := card_erase_add_one h61
  obtain ⟨Q,hQ,nonid,_,root⟩ := high_supplier_of_capacity (m := 7) (b := 11)
    hv balance hs (by omega) (by decide) (by omega)
  have hQv : Q ∈ v.primeFactors := (mem_filter.mp hQ).1
  have big := billion_lt_high_fifth_root (Nat.prime_of_mem_primeFactors hQv).pos nonid
    ((pow_dvd_pow 61 (by decide : 11 ≤ 12)).trans root)
  have live := six_potential_suppliers_of_large_prime hv balance hs (by omega) ⟨Q,hQv,big⟩
  obtain ⟨p,hp,nid,len,lift⟩ := high_supplier_of_live_capacity (m := 6) (b := 17)
    hv balance hs live (by decide) (by omega)
  obtain ⟨pv,away⟩ := mem_filter.mp hp
  have prime := Nat.prime_of_mem_primeFactors pv
  have gt := billion_lt_high_fifth_root prime.pos nid
    ((pow_dvd_pow 61 (by decide : 11 ≤ 18)).trans lift)
  have h2 : ¬2 ∣ p := fun hd => ((Nat.dvd_prime prime).mp hd).elim (by decide) (by omega)
  have h3 : ¬3 ∣ p := fun hd => ((Nat.dvd_prime prime).mp hd).elim (by decide) (by omega)
  have hmod : p%3 ≠ 1 := fun eq => away (by simp [hs p pv eq])
  have size := eighteenth_fifth_root_size_of_five_mod_six prime.one_lt (by omega) lift
  obtain ⟨pd,body⟩ := cofactor_supplier_in_witness hv balance decomp pv nid len lift
  exact ⟨p,pd,size,body⟩

/-- The order and length restrictions on the supplier independently of size. -/
theorem five_thirds_eighteenth_lift_of_card_le_eleven {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) :
    ∃ p ∈ d.primeFactors, ¬61 ∣ p-1 ∧ 5 ∣ d.factorization p+1 ∧ 61^18 ∣ p^5-1 ∧
      orderOf (p : ZMod 61) = 5 ∧ 61 ∣ sigma 1 (p^d.factorization p) := by
  obtain ⟨p,hp,_,hs⟩ := five_thirds_large_eighteenth_lift_of_card_le_eleven hd h hc small
  exact ⟨p,hp,hs⟩

end OddPerfect.FiveThirds
