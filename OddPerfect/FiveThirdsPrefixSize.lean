module

public import OddPerfect.FiveThirdsPrefixGap
import OddPerfect.LabelProductBound
import OddPerfect.AbundancyLimit
import OddPerfect.TothAbundancy

/-!
# A height bound for the 65/61 cofactor with eight prime factors

BRANCH_MAP: A1. Closure: eight prime factors force a second base below 201.
Starting the prefix product at 200 gives a size bound sharp enough to
contradict the lower bound on the cubic supplier at length 107.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

set_option exponentiation.threshold 16384 in
/-- Remove the two known opening labels from the initial product. Each other
label in the prefix costs at most one factor of 200, while removing it also
reduces the exponent in the prefix product bound. -/
private theorem height_of_two_small_labels {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (label : ι → ℕ) {c a : ι} (hc : c ∈ s) (ha : a ∈ s) (ne : a ≠ c)
    (h61 : label c = 61) (low : label a ≤ 200) (card : s.card ≤ 16)
    (bound : 1040*s.prod label ≤
      (1040*(s.filter (fun i => label i ≤ 200)).prod label)^
        (2^(s.filter (fun i => 200 < label i)).card)) :
    s.prod label < 62^65536 := by
  let F := s.filter (fun i => label i ≤ 200)
  let R := s.filter (fun i => 200 < label i)
  let T := (F.erase c).erase a
  have hcF : c ∈ F := mem_filter.mpr ⟨hc, by rw [h61]; decide⟩
  have haF : a ∈ F.erase c := mem_erase.mpr ⟨ne, mem_filter.mpr ⟨ha, low⟩⟩
  have total : F.card + R.card = s.card := by
    simpa only [F, R, not_le] using s.card_filter_add_card_filter_not (fun i => label i ≤ 200)
  have room : T.card + R.card ≤ 14 := by
    have s₁ := card_erase_add_one hcF
    have s₂ := card_erase_add_one haF
    change T.card+1 = (F.erase c).card at s₂
    omega
  have tail : T.prod label ≤ 200^T.card := by
    calc
      T.prod label ≤ T.prod (fun _ => 200) :=
        prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i hi =>
          (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hi))).2)
      _ = 200^T.card := by simp
  have first : F.prod label = 61*(label a*T.prod label) := by
    calc
      F.prod label = label c * (F.erase c).prod label := (mul_prod_erase F label hcF).symm
      _ = 61*(label a*T.prod label) := by rw [h61, ← mul_prod_erase (F.erase c) label haF]
  have start : 1040*F.prod label ≤ 12688000^(2^T.card) := by
    calc
      1040*F.prod label ≤ 1040*(61*(200*(200^T.card))) := by rw [first]; gcongr
      _ = 12688000*200^T.card := by ring
      _ ≤ 12688000^(T.card+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ ≤ 12688000^(2^T.card) := Nat.pow_le_pow_right (by decide) (Nat.lt_two_pow_self)
  change 1040*s.prod label ≤ (1040*F.prod label)^(2^R.card) at bound
  calc
    s.prod label ≤ 1040*s.prod label := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ (1040*F.prod label)^(2^R.card) := bound
    _ ≤ (12688000^(2^T.card))^(2^R.card) := Nat.pow_le_pow_left start _
    _ = 12688000^(2^(T.card+R.card)) := by rw [← pow_mul, pow_add]
    _ ≤ 12688000^16384 := Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide : 0 < 2) room)
    _ < (62^4)^16384 := Nat.pow_lt_pow_left (n := 16384) (by decide : 12688000 < 62^4) (by decide)
    _ = 62^65536 := by rw [← pow_mul]


/-- Absent a second base at most 200, the seven other components cannot
raise the abundancy from 61/60 to the required 65/61. -/
private theorem second_small_base {v : ℕ} (hv : 0 < v) (balance : 61*sigma 1 v = 65*v)
    (small : v.primeFactors.card ≤ 8) (h61 : 61 ∈ v.primeFactors) :
    ∃ a ∈ v.primeFactors.erase 61, a ≤ 200 := by
  let S := v.primeFactors.erase 61
  let f := fun p => componentAbundancy p (v.factorization p)
  have room : S.card ≤ 7 := by
    have card := card_erase_add_one h61
    change S.card+1 = _ at card
    omega
  have eqn := OddPerfect.Toth.sigma_ratio_product hv
  have ratio : (sigma 1 v : ℚ)/v = 65/61 := by
    apply (div_eq_div_iff (by exact_mod_cast hv.ne') (by norm_num)).mpr
    exact_mod_cast (show sigma 1 v*61 = 65*v by simpa [Nat.mul_comm 61] using balance)
  rw [ratio] at eqn
  change (65/61 : ℚ) = v.primeFactors.prod f at eqn
  rw [← mul_prod_erase _ f h61] at eqn
  change (65/61 : ℚ) = f 61*S.prod f at eqn
  have ceil {p} (hp : p ∈ v.primeFactors) : f p ≤ primeAbundancyLimit p := by
    have gt := (Nat.prime_of_mem_primeFactors hp).one_lt
    simpa [f, primeAbundancyLimit, Nat.cast_sub gt.le] using (componentAbundancy_lt_limit gt _).le
  have pos (p) : 0 ≤ f p := zero_le_one.trans (one_le_componentAbundancy _ _)
  by_contra! far
  have other : S.prod f ≤ primeAbundancyLimit 201^7 := calc
    S.prod f ≤ S.prod (fun _ => primeAbundancyLimit 201) := by
      apply prod_le_prod₀ (fun p _ => pos p)
      intro p hp
      exact (ceil (mem_of_mem_erase hp)).trans (primeAbundancyLimit_antitone (by decide) (far p hp))
    _ = _ ^ S.card := by simp
    _ ≤ _ := pow_le_pow_right₀ (by norm_num [primeAbundancyLimit] : 1 ≤ primeAbundancyLimit 201) room
  have total := mul_le_mul (ceil h61) other (prod_nonneg (fun p _ => pos p)) ((pos 61).trans (ceil h61))
  exact (by norm_num [primeAbundancyLimit] : primeAbundancyLimit 61 * primeAbundancyLimit 201^7 < 65/61).not_ge
    (eqn.le.trans total)

/-- Every positive cofactor of abundancy 65/61 with at most eight distinct
prime factors satisfies the uniform height bound used at length 107. -/
theorem cofactor_lt_height_of_card_le_eight {v : ℕ} (hv : 0 < v)
    (balance : 61*sigma 1 v = 65*v) (small : v.primeFactors.card ≤ 8) : v < 62^65536 := by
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
  have pairs : ∀ i ∈ s, 1 < label i ∧
      (PrefixGap.numer v i = label i ∧ PrefixGap.denom v i = label i-1 ∨
       PrefixGap.numer v i = label i-1 ∧ PrefixGap.denom v i = label i) := by
    intro i hi
    cases i with
    | inl p => exact ⟨(Nat.prime_of_mem_primeFactors (inl_mem_disjSum.mp hi)).one_lt, Or.inl ⟨rfl, rfl⟩⟩
    | inr p =>
      have prime := Nat.prime_of_mem_primeFactors (inr_mem_disjSum.mp hi)
      exact ⟨one_lt_pow₀ prime.one_lt (Nat.succ_ne_zero _), Or.inr ⟨rfl, rfl⟩⟩
  have bound := product_bound_above_prefix_ratio s label (PrefixGap.numer v) (PrefixGap.denom v)
    (k := 16) (u := 61) (v := 65) (M := 65) card (by decide) (by decide) (by decide) (by decide)
    (PrefixGap.full hv balance) pairs (PrefixGap.gap hv balance) 200
  have labels := height_of_two_small_labels s label
    (c := .inl 61) (a := .inl a) (inl_mem_disjSum.mpr h61) (inl_mem_disjSum.mpr mem)
    (fun eq => different (Sum.inl.inj eq)) rfl low card bound
  have powers : v ≤ v.primeFactors.prod (fun p => p^(v.factorization p+1)) := calc
    v = v.primeFactors.prod (fun p => p^v.factorization p) := Nat.prod_primeFactors_pow_factorization hv.ne'
    _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp =>
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (Nat.le_succ _))
  have positive : 0 < v.primeFactors.prod id := prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)
  apply lt_of_le_of_lt _ labels
  simpa [s, label, PrefixGap.indices, PrefixGap.label] using
    powers.trans (Nat.le_mul_of_pos_left _ positive)

end OddPerfect.FiveThirds
