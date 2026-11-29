module

public import OddPerfect.FiveThirdsRankHeightBound
public import OddPerfect.FiveThirdsFourSmallRank
public import OddPerfect.FiveThirdsLength191
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import all OddPerfect.FiveThirdsLength53Intervals

/-!
# An upper bound from the four smallest free cofactor primes

BRANCH_MAP: A1. For eight primes, reserve 61 and an actual supplier above
10^32. The four smallest remaining primes have a bounded product. One
further opening prime lies below 10^17, leaving ten label doublings.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset
local notation "I" => componentAbundancy
local notation "H" => primeAbundancyLimit

private abbrev K : ℕ := 10^17
private abbrev C : ℕ := 59100838626068693

/-- Once 61 and the large supplier are removed, exactly six free primes
account for the variable factors in the rank calculation. -/
private theorem six_free_components {v q : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (eight : v.primeFactors.card = 8)
    (mem : q ∈ v.primeFactors) (large : 10^32 < q) (height : 190 ≤ v.factorization 61) :
    ∃ xs : List ℕ, xs.Pairwise (· < ·) ∧ xs.length = 6 ∧
      (∀ p ∈ xs, p ∈ v.primeFactors.erase 61) ∧
      (∀ p ∈ xs, p.Prime ∧ p%6=5 ∧ 4≤v.factorization p ∧
        (v.factorization p%6=0 ∨ v.factorization p%6=4)) ∧
      I 61 190 * (xs.map (fun p => I p (v.factorization p))).prod ≤ (65/61:ℚ) ∧
      (65/61:ℚ) ≤ H 61 * H (10^32) * (xs.map (fun p => I p (v.factorization p))).prod := by
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩
  let S : Finset ℕ := {61,q}
  let R := v.primeFactors \ S
  let f := fun p => I p (v.factorization p)
  have away : 61 ≠ q := by omega
  have inc : S ⊆ v.primeFactors := by
    intro p hp
    simp only [S,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have card : S.card = 2 := by simp [S,away]
  have prodS : S.prod f = f 61 * f q := by simp [S,away]
  have nn (p : ℕ) := zero_le_one.trans (one_le_componentAbundancy p (v.factorization p))
  have perm : ((R.sort).map f).prod = R.prod f :=
    ((R.sort_perm_toList (· ≤ ·)).map f).prod_eq.trans (prod_map_toList R f)
  have eqn : (65/61:ℚ) = S.prod f * ((R.sort).map f).prod := by
    rw [perm,mul_comm,prod_sdiff inc]
    exact FortyOneThreeLarge.exact_product hv h
  have actual {p} (pm : p ∈ R.sort) : p ∈ v.primeFactors.erase 61 := by
    obtain ⟨pv,out⟩ := mem_sdiff.mp ((R.mem_sort (· ≤ ·)).mp pm)
    exact mem_erase.mpr ⟨fun eq => out (by simp [S,eq]),pv⟩
  have rest : 0 ≤ ((R.sort).map f).prod := perm ▸ zero_le_one.trans
    (one_le_prod₀ (fun p _ => one_le_componentAbundancy p (v.factorization p)))
  refine ⟨R.sort, (sortedLT_sort R).pairwise, ?_, fun _ hp => actual hp, ?_, ?_, ?_⟩
  · rw [length_sort,show R.card = v.primeFactors.card-S.card from card_sdiff_of_subset inc,eight,card]
  · intro p hp
    obtain ⟨ne,pm⟩ := mem_erase.mp (actual hp)
    obtain ⟨res,_,floor⟩ := FortyOneThreeLarge.basic_residues hv h hs pm ne
    exact ⟨Nat.prime_of_mem_primeFactors pm,res,floor,cofactor_exponents_mod_six hv h hs pm⟩
  · have lower : I 61 190 ≤ S.prod f := by
      rw [prodS]
      exact ((componentAbundancy_strictMono (b := 61) (by decide)).monotone height).trans
        (le_mul_of_one_le_right (nn 61) (one_le_componentAbundancy q _))
    have lo := (mul_le_mul_of_nonneg_right lower rest).trans eqn.ge
    dsimp only [f] at lo
    exact lo
  · have ceil {p : ℕ} (pm : p ∈ v.primeFactors) : f p ≤ H p := by
      have gt := (Nat.prime_of_mem_primeFactors pm).one_lt
      simpa only [f,primeAbundancyLimit,Nat.cast_sub gt.le,Nat.cast_one] using (componentAbundancy_lt_limit gt _).le
    have upper : S.prod f ≤ H 61 * H (10^32) := by
      rw [prodS]
      exact mul_le_mul (ceil h61) ((ceil mem).trans (primeAbundancyLimit_antitone (by decide) large.le))
        (nn q) ((nn 61).trans (ceil h61))
    have hi := eqn.le.trans (mul_le_mul_of_nonneg_right upper rest)
    dsimp only [f] at hi
    exact hi

private theorem four_small_bases {v q : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (eight : v.primeFactors.card = 8)
    (mem : q ∈ v.primeFactors) (large : 10^32 < q) (height : 190 ≤ v.factorization 61) :
    ∃ D : Finset ℕ, D ⊆ v.primeFactors.erase 61 ∧ D.card = 4 ∧ D.prod id ≤ C := by
  obtain ⟨xs,sorted,six,free,good,lower,upper⟩ := six_free_components hv h hs eight mem large height
  have product := FourSmallRank.prod_take_four_le (v.factorization ·) sorted good six lower upper
  have nd : xs.Nodup := sorted.imp (fun lt => Nat.ne_of_lt lt)
  have taken := (List.take_sublist 4 xs).nodup nd
  refine ⟨(xs.take 4).toFinset, fun p hp => free p (List.mem_of_mem_take (List.mem_toFinset.mp hp)), ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup taken,List.length_take,six]
    decide
  · rw [List.prod_toFinset id taken,List.map_id_fun]
    exact product

/-- At least six opening primes lie below the cutoff. Adjoin 61 and one
further such prime to the four bounded by the rank calculation. -/
private theorem eight_prime_height {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (eight : v.primeFactors.card = 8)
    {D : Finset ℕ} (sub : D ⊆ v.primeFactors.erase 61) (four : D.card=4) (rank : D.prod id ≤ C) :
    1040*v ≤ (1040*(61*C*K))^(2^10) := by
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩
  have no61 : 61 ∉ D := fun p => (mem_erase.mp (sub p)).1 rfl
  let F := insert 61 D
  let Q := v.primeFactors.filter (fun p => p ≤ K)
  have fcard : F.card = 5 := by simp [F,no61,four]
  have sizes : Q.card + (v.primeFactors.filter (fun p => K < p)).card = v.primeFactors.card := by
    simpa only [Q,not_le] using v.primeFactors.card_filter_add_card_filter_not (fun p => p≤K)
  have big := cofactor_at_most_two_primes_above_ten_pow_seventeen hv h hs eight.le
  change (v.primeFactors.filter (fun p => K<p)).card ≤ 2 at big
  obtain ⟨t,ht,out⟩ := exists_mem_notMem_of_card_lt_card (show F.card < Q.card by omega)
  obtain ⟨tm,tle⟩ := mem_filter.mp ht
  have positive : 0 < D.prod id := prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (mem_erase.mp (sub hp)).2).pos)
  have primeCut {p : ℕ} (hp : p ∈ D) : p ≤ K :=
    ((Nat.le_of_dvd positive (dvd_prod_of_mem id hp)).trans rank).trans (by decide)
  have fsub : F ⊆ Q := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_filter.mpr ⟨h61,by decide⟩
    · exact mem_filter.mpr ⟨(mem_erase.mp (sub hp)).2,primeCut hp⟩
  let B := insert t F
  have bsub : B ⊆ Q := insert_subset ht fsub
  have bcard : B.card = 6 := by simp [B,out,fcard]
  have bprod : B.prod id ≤ 61*C*K := by
    rw [show B.prod id = t*(61*D.prod id) by
      simp only [B,F,prod_insert out,prod_insert no61,id_eq]]
    exact (Nat.mul_le_mul tle (Nat.mul_le_mul_left 61 rank)).trans_eq (Nat.mul_comm _ _)
  apply cofactor_height_from_chosen_primes hv h eight.le B (bsub.trans (filter_subset _ _))
    (fun _ hp => (mem_filter.mp (bsub hp)).2) bprod (by decide) (by decide)
  omega

/-- Every positive 5/3 witness with at most two primes one modulo three
and at most eleven primes in 5d has exponent at 61 at most 11056. -/
theorem five_thirds_sixty_one_exponent_le_11056 {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (small : (5*d).primeFactors.card ≤ 11) :
    d.factorization 61 ≤ 11056 := by
  obtain ⟨v,decomp,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have card := cofactor_support_card_add_three hv bal decomp
  rw [same]
  by_cases seven : v.primeFactors.card ≤ 7
  · exact cofactor_exponent_le_11056_of_card_le_seven hv bal hs seven
  have eight : v.primeFactors.card = 8 := by omega
  obtain ⟨q,mem,large⟩ := five_thirds_large_cofactor_prime hd h hc small hv decomp
  have height := (five_thirds_sixty_one_exponent_range_of_card_le_eleven hd h hc small).1
  rw [same] at height
  obtain ⟨D,sub,sz,prod⟩ := four_small_bases hv bal hs eight mem large height
  apply cofactor_exponent_le_11056_of_height hv bal hs (eight_prime_height hv bal hs eight sub sz prod)
  decide +kernel

end OddPerfect.FiveThirds
