module

public import OddPerfect.FiveThirdsLengthsThrough185
public import OddPerfect.FiveThirdsFourSlotSupport
import all OddPerfect.FiveThirdsPrefixSize
import OddPerfect.LabelProductBound
import OddPerfect.FiveThirdsComponentSize

/-!
# The upper endpoint for the exponent of 61

BRANCH_MAP: A1. Closure: at most two opening labels exceed ten to the
seventeenth. Bounding the product of the other labels at that threshold
removes every previously surviving exponent above 21532.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private abbrev cutoff : ℕ := 10^17
private abbrev startingProduct : ℕ := 12688000 * cutoff^4

set_option exponentiation.threshold 1024 in
/-- At most ten labels remain after this prefix. Two opening labels cost
at most 61 and 200. Any additional prefix labels beyond the first six
reduce the number of exponent doublings still available. -/
private theorem limited_prefix_product {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (label : ι → ℕ) {c a : ι} (hc : c ∈ s) (ha : a ∈ s) (ne : a ≠ c)
    (h61 : label c = 61) (low : label a ≤ 200) (card : s.card ≤ 16)
    (late : (s.filter (fun i => cutoff < label i)).card ≤ 10)
    (bound : 1040*s.prod label ≤
      (1040*(s.filter (fun i => label i ≤ cutoff)).prod label)^
        (2^(s.filter (fun i => cutoff < label i)).card)) :
    1040*s.prod label ≤ startingProduct^1024 := by
  let F := s.filter (fun i => label i ≤ cutoff)
  let R := s.filter (fun i => cutoff < label i)
  let T := (F.erase c).erase a
  have hcF : c ∈ F := mem_filter.mpr ⟨hc, h61 ▸ (by decide : 61 ≤ cutoff)⟩
  have haF : a ∈ F.erase c := mem_erase.mpr ⟨ne, mem_filter.mpr ⟨ha, low.trans (by decide)⟩⟩
  have total : F.card+R.card = s.card := by
    simpa only [F,R,not_le] using s.card_filter_add_card_filter_not (fun i => label i ≤ cutoff)
  have room : T.card-4 + R.card ≤ 10 := by
    have s₁ := card_erase_add_one hcF
    have s₂ := card_erase_add_one haF
    change T.card+1 = (F.erase c).card at s₂
    change R.card ≤ 10 at late
    omega
  have tail : T.prod label ≤ cutoff^T.card := by
    calc
      T.prod label ≤ T.prod (fun _ => cutoff) :=
        prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i hi =>
          (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hi))).2)
      _ = cutoff^T.card := by simp
  have first : F.prod label = 61*(label a*T.prod label) := by
    calc
      F.prod label = label c * (F.erase c).prod label := (mul_prod_erase F label hcF).symm
      _ = 61*(label a*T.prod label) := by rw [h61, ← mul_prod_erase (F.erase c) label haF]
  have multiple : T.card ≤ 4*2^(T.card-4) := by
    have := Nat.lt_two_pow_self (n := T.card-4)
    omega
  have start : 1040*F.prod label ≤ startingProduct^(2^(T.card-4)) := by
    calc
      1040*F.prod label ≤ 1040*(61*(200*(cutoff^T.card))) := by rw [first]; gcongr
      _ = 12688000*cutoff^T.card := by ring
      _ ≤ 12688000^(2^(T.card-4)) * cutoff^(4*2^(T.card-4)) := by
        apply Nat.mul_le_mul
        · have le := Nat.pow_le_pow_right (n := 12688000) (by decide)
            (show 1 ≤ 2^(T.card-4) from Nat.one_le_pow _ _ (by decide))
          simpa only [pow_one] using le
        · exact Nat.pow_le_pow_right (by decide) multiple
      _ = startingProduct^(2^(T.card-4)) := by
        rw [startingProduct, mul_pow, pow_mul cutoff 4 (2^(T.card-4))]
  change 1040*s.prod label ≤ (1040*F.prod label)^(2^R.card) at bound
  calc
    1040*s.prod label ≤ (1040*F.prod label)^(2^R.card) := bound
    _ ≤ (startingProduct^(2^(T.card-4)))^(2^R.card) := Nat.pow_le_pow_left start _
    _ = startingProduct^(2^(T.card-4+R.card)) := by rw [←pow_mul,pow_add]
    _ ≤ startingProduct^1024 := Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide : 0 < 2) room)

private theorem cofactor_limited_height {v : ℕ} (hv : 0 < v) (balance : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (small : v.primeFactors.card ≤ 8) :
    1040*v ≤ startingProduct^1024 := by
  let s := PrefixGap.indices v
  let label := PrefixGap.label v
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv balance).2.2.2, hv.ne'⟩
  obtain ⟨a,ha,low⟩ := second_small_base hv balance small h61
  obtain ⟨different, mem⟩ := mem_erase.mp ha
  have card : s.card ≤ 16 := by
    change (v.primeFactors.disjSum v.primeFactors).card ≤ 16
    rw [card_disjSum]
    omega
  have big := cofactor_at_most_two_primes_above_ten_pow_seventeen hv balance hs small
  have late : (s.filter (fun i => cutoff < label i)).card ≤ 10 := by
    let P := v.primeFactors.filter (fun p => cutoff < p)
    have inc : s.filter (fun i => cutoff < label i) ⊆ P.disjSum v.primeFactors := by
      intro i hi
      obtain ⟨mem,gt⟩ := mem_filter.mp hi
      cases i with
      | inl p => exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨inl_mem_disjSum.mp mem, gt⟩)
      | inr p => exact inr_mem_disjSum.mpr (inr_mem_disjSum.mp mem)
    have le := card_le_card inc
    rw [card_disjSum] at le
    change P.card ≤ 2 at big
    omega
  have pairs : ∀ i ∈ s, 1 < label i ∧
      (PrefixGap.numer v i = label i ∧ PrefixGap.denom v i = label i-1 ∨
       PrefixGap.numer v i = label i-1 ∧ PrefixGap.denom v i = label i) := by
    intro i hi
    cases i with
    | inl p => exact ⟨(Nat.prime_of_mem_primeFactors (inl_mem_disjSum.mp hi)).one_lt, Or.inl ⟨rfl,rfl⟩⟩
    | inr p =>
      have prime := Nat.prime_of_mem_primeFactors (inr_mem_disjSum.mp hi)
      exact ⟨one_lt_pow₀ prime.one_lt (Nat.succ_ne_zero _), Or.inr ⟨rfl,rfl⟩⟩
  have bound := product_bound_above_prefix_ratio s label (PrefixGap.numer v) (PrefixGap.denom v)
    (k := 16) (u := 61) (v := 65) (M := 65) card (by decide) (by decide) (by decide) (by decide)
    (PrefixGap.full hv balance) pairs (PrefixGap.gap hv balance) cutoff
  have labels := limited_prefix_product s label (c := .inl 61) (a := .inl a)
    (inl_mem_disjSum.mpr h61) (inl_mem_disjSum.mpr mem) (fun eq => different (Sum.inl.inj eq))
    rfl low card late bound
  have positive : 0 < v.primeFactors.prod id := prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have powers : v ≤ v.primeFactors.prod (fun p => p^(v.factorization p+1)) := calc
    v = v.primeFactors.prod (fun p => p^v.factorization p) := Nat.prod_primeFactors_pow_factorization hv.ne'
    _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp =>
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (Nat.le_succ _))
  have pbound : v ≤ s.prod label := by
    simpa [s, label, PrefixGap.indices, PrefixGap.label] using
      powers.trans (Nat.le_mul_of_pos_left _ positive)
  exact (Nat.mul_le_mul_left 1040 pbound).trans labels

private theorem endpoint : startingProduct^1024 < 16*(61:ℕ)^(2*21538) := by decide +kernel

set_option exponentiation.threshold 44000 in
/-- With at most two large opening labels, the exponent at 61 is at most
21532 throughout the eight-prime cofactor family. -/
theorem cofactor_sixty_one_exponent_le_21532 {v : ℕ} (hv : 0 < v) (balance : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (small : v.primeFactors.card ≤ 8) :
    v.factorization 61 ≤ 21532 := by
  have mem : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv balance).2.2.2, hv.ne'⟩
  have square := Nat.mul_le_mul_left 16 (cofactor_component_square_le hv balance mem)
  rw [← Nat.mul_assoc] at square
  have upper := (square.trans (cofactor_limited_height hv balance hs small)).trans_lt endpoint
  have below : v.factorization 61 < 21538 := by
    by_contra! large
    exact upper.not_ge (Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_right (by decide : 0 < 61) (Nat.mul_le_mul_left 2 large)))
  have rem := sixty_one_exponent_mod_six hv balance hs
  omega

/-- The same upper endpoint in the original eleven-prime witness. -/
theorem five_thirds_sixty_one_exponent_le_21532 {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (small : (5*d).primeFactors.card ≤ 11) :
    d.factorization 61 ≤ 21532 := by
  obtain ⟨v,decomp,hv,balance,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have card := cofactor_support_card_add_three hv balance decomp
  rw [same]
  exact cofactor_sixty_one_exponent_le_21532 hv balance hs (by omega)

/-- The remaining exponent at 61 belongs to the indicated finite interval
and is four modulo six. -/
theorem five_thirds_sixty_one_bounded_exponent {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (small : (5*d).primeFactors.card ≤ 11) :
    190 ≤ d.factorization 61 ∧ d.factorization 61 ≤ 21532 ∧ d.factorization 61%6 = 4 := by
  have previous := five_thirds_sixty_one_exponent_range_of_card_le_eleven hd h hc small
  exact ⟨previous.1, five_thirds_sixty_one_exponent_le_21532 hd h hc small, previous.2.2⟩

end OddPerfect.FiveThirds
