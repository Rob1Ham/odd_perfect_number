module

public import OddPerfect.FiveThirdsFortyOneThreeLarge
import OddPerfect.FiveThirdsTwelveFixedFloor
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import all OddPerfect.FiveThirdsLength53Intervals

/-!
# A bound for a third large cofactor prime

BRANCH_MAP: A1. With at most nine cofactor primes and every ordinary base
at least 83, three distinct primes at least 99212 leave at most five ordinary
bases after reserving 61. The fourth powers and limiting indices of the
fifteen eligible bases below 239 exclude every choice for these five places.
-/
public section
namespace OddPerfect.FiveThirds.TwelveThirdPrime
open ArithmeticFunction Finset
private abbrev H := primeAbundancyLimit
private abbrev I := componentAbundancy
private abbrev T : ℚ := 65/61
private abbrev bases : Finset ℕ := {83,89,101,107,113,131,137,149,167,173,179,191,197,227,233}

private theorem eligible : ∀ i : Fin 239, 83 ≤ i.val → i.val.Prime → i.val%6=5 → i.val ∈ bases := by
  decide +kernel

-- Maximum attained at {83,89,101,107} with one remaining place bounded at 239.
private abbrev largest : ℚ := 1163860653911/1092271488000

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private theorem table : ∀ S ∈ bases.powerset, S.card ≤ 5 →
    T < I 61 4 * S.prod (fun p => I p 4) ∨
    H 61 * S.prod H * H 239 ^ (5-S.card) ≤ largest := by
  decide +kernel

private theorem prod_cap {v : ℕ} (s : Finset ℕ) {b k : ℕ} (hb : 1 < b)
    (ge : ∀ p ∈ s, b ≤ p) (count : s.card ≤ k) :
    s.prod (fun p => I p (v.factorization p)) ≤ H b ^ k := by
  have upper := Length53Intervals.prod_cap (e := v.factorization) (xs := s.toList) hb
    (fun p hp => ge p (mem_toList.mp hp)) (by simpa using count)
  simpa only [Length53Intervals.prodI, prod_map_toList] using upper

/-- If the least prime other than 61 is at least 83, the third largest
prime factor of a nine-prime two-residue cofactor is strictly below 99212. -/
theorem at_most_two_ge_99212 {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (count : v.primeFactors.card ≤ 9)
    (floor : ∀ p ∈ v.primeFactors, p≠61 → 83 ≤ p) :
    (v.primeFactors.filter (fun p => 99212 ≤ p)).card ≤ 2 := by
  by_contra! many
  obtain ⟨G, gmem, gcard⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
  have ge {p} (hp : p ∈ G) : 99212 ≤ p := (mem_filter.mp (gmem hp)).2
  have m61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩
  let A := v.primeFactors.erase 61
  have gsub : G ⊆ A := fun p hp => mem_erase.mpr
    ⟨by have := ge hp; omega,(mem_filter.mp (gmem hp)).1⟩
  let R := A \ G
  let S := R.filter (· < 239)
  have sub : S ⊆ R := filter_subset _ _
  have inA : R ⊆ A := sdiff_subset
  have inV : A ⊆ v.primeFactors := erase_subset _ _
  have cat : S ⊆ bases := by
    intro p hp
    obtain ⟨r,lt⟩ := mem_filter.mp hp
    have am := inA r
    have pm := inV am
    have ne := ne_of_mem_erase am
    exact eligible ⟨p,lt⟩ (floor p pm ne) (Nat.prime_of_mem_primeFactors pm)
      (FortyOneThreeLarge.basic_residues hv h hs pm ne).1
  have ac : A.card + 1 = v.primeFactors.card := card_erase_add_one m61
  have rc : R.card = A.card-G.card := card_sdiff_of_subset gsub
  have sc := card_le_card sub
  have cnt : S.card ≤ 5 := by omega
  let f := fun p => I p (v.factorization p)
  have one (s : Finset ℕ) : 1 ≤ s.prod f := one_le_prod₀ (fun _ _ => one_le_componentAbundancy ..)
  have nn (s : Finset ℕ) : 0 ≤ s.prod f := zero_le_one.trans (one s)
  have split : T = f 61 * (G.prod f * (S.prod f * (R \ S).prod f)) := by
    rw [mul_comm (S.prod f), prod_sdiff sub, mul_comm (G.prod f), prod_sdiff gsub,
      mul_prod_erase _ f m61]
    exact FortyOneThreeLarge.exact_product hv h
  have l1 : I 61 4 ≤ f 61 := (componentAbundancy_strictMono (by decide : 0<61)).monotone
    (FortyOneThreeLarge.four_le hv h hs m61)
  have sv := sub.trans (inA.trans inV)
  have l2 := FortyOneThreeLarge.floor_product S (fun _ => 4) sv
    (fun p hp => FortyOneThreeLarge.four_le hv h hs (sv hp))
  have u1 : f 61 ≤ H 61 := Length53Intervals.upper_base (by decide) le_rfl _
  have u2 : S.prod f ≤ S.prod H := prod_le_prod₀
    (fun p _ => zero_le_one.trans (one_le_componentAbundancy ..))
    (fun p hp => Length53Intervals.upper_base (Nat.prime_of_mem_primeFactors (sv hp)).one_lt le_rfl _)
  have ug : G.prod f ≤ H 99212 ^ 3 := prod_cap G (by decide) (fun _ hp => ge hp) gcard.le
  have ur : (R \ S).prod f ≤ H 239 ^ (5-S.card) := by
    apply prod_cap _ (by decide)
    · intro p hp
      obtain ⟨pm,out⟩ := mem_sdiff.mp hp
      by_contra! lt
      exact out (mem_filter.mpr ⟨pm,lt⟩)
    · rw [card_sdiff_of_subset sub]
      omega
  rcases table S (mem_powerset.mpr cat) cnt with excess | limit
  · have lo := mul_le_mul l1 l2 (prod_nonneg (fun _ _ => zero_le_one.trans (one_le_componentAbundancy ..)))
        (zero_le_one.trans (one_le_componentAbundancy ..))
    have tail := le_mul_of_one_le_right (nn S) (one (R \ S))
    have rest := le_mul_of_one_le_left (nn S) (one G)
    rw [split] at excess
    exact excess.not_ge (lo.trans (mul_le_mul_of_nonneg_left
      (rest.trans (mul_le_mul_of_nonneg_left tail (nn G)))
      (zero_le_one.trans (one_le_componentAbundancy ..))))
  · have b := mul_le_mul u2 ur (nn _) ((nn S).trans u2)
    have c := mul_le_mul ug b (mul_nonneg (nn _) (nn _)) (by decide +kernel)
    have d := mul_le_mul u1 c (mul_nonneg (nn _) (mul_nonneg (nn _) (nn _))) (by decide +kernel)
    have bound : T ≤ largest * H 99212 ^ 3 := calc
      _ ≤ _ := split.le.trans d
      _ = H 61 * S.prod H * H 239 ^ (5-S.card) * H 99212 ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right limit (by decide +kernel)
    exact (by decide +kernel : largest * H 99212 ^ 3 < T).not_ge bound

/-- In an original five-thirds witness, three primes at least 99212 force a
divisor from this explicit list even when no ordinary prime is prescribed. -/
theorem small_divisor_of_three_large {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (count : (5*d).primeFactors.card ≤ 12)
    (large : 3 ≤ ((5*d).primeFactors.filter (fun p => 99212 ≤ p)).card) :
    ∃ p ∈ [23,29,41,47,53,59,71], p ∣ d := by
  obtain ⟨v,decomp,hv,bal,hs,_⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have card := cofactor_support_card_add_three hv bal decomp
  have move : (5*d).primeFactors.filter (fun p => 99212 ≤ p) ⊆
      v.primeFactors.filter (fun p => 99212 ≤ p) := by
    intro p hp
    obtain ⟨mem,ge⟩ := mem_filter.mp hp
    rw [decomp,←Nat.mul_assoc,Nat.primeFactors_mul (by decide) hv.ne'] at mem
    apply mem_filter.mpr
    refine ⟨(mem_union.mp mem).resolve_left (fun bad => ?_),ge⟩
    have := Nat.le_of_dvd (by decide : 0 < 5*(3^2*13^2)) (Nat.dvd_of_mem_primeFactors bad)
    omega
  have three := large.trans (card_le_card move)
  have some : ¬ (∀ p ∈ v.primeFactors, p ≠ 61 → 83 ≤ p) := fun floor =>
    (at_most_two_ge_99212 hv bal hs (by omega) floor).not_gt three
  push Not at some
  obtain ⟨p,pm,away,small⟩ := some
  have m61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv bal).2.2.2,hv.ne'⟩
  have lo : 20 < p := TwelveFixedFloor.additional_prime_gt_of_fourth_powers hv bal hs {61}
    (singleton_subset_iff.mpr m61) pm (by simpa using away) (by decide +kernel)
  have list : ∀ i : Fin 83, 20 < i.val → i.val.Prime → i.val%6=5 →
      i.val ∈ [23,29,41,47,53,59,71] := by decide +kernel
  refine ⟨p,list ⟨p,small⟩ lo (Nat.prime_of_mem_primeFactors pm)
    (FortyOneThreeLarge.basic_residues hv bal hs pm away).1,?_⟩
  rw [decomp]
  exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors pm) _

end OddPerfect.FiveThirds.TwelveThirdPrime
