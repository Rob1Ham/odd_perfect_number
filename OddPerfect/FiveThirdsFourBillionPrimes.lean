module

public import OddPerfect.FiveThirdsFourSlotSearch
public import OddPerfect.FiveThirdsFortyOneThreeLarge
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import all OddPerfect.FiveThirdsFourSlotGrid

/-!
# At most three cofactor primes exceed 600 million

BRANCH_MAP: A1. Four such primes and 61 leave at most three free positions
in an eight-prime cofactor. Bounding the four contributions simultaneously,
every interval for the remaining positions misses 65/61.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset FourSlotGrid FourSlotSearch

private abbrev cutoff := 600000000

private def upperEndpoint : ℕ :=
  let u := lim cutoff
  hiTimes (hiTimes (hiTimes (hiTimes (lim 61) u) u) u) u

private theorem grid {k : ℕ} (bound : k ≤ 3) :
    iCheck k 5 (lowH 61 4) upperEndpoint = true := by
  have checked : (List.range 4).all (fun j => iCheck j 5 (lowH 61 4) upperEndpoint) = true := by
    decide +kernel
  exact List.all_eq_true.mp checked k (List.mem_range.mpr (by omega))

/-- In a positive cofactor of index 65/61 with at most eight prime divisors
and no prime one modulo three other than 61, at most three primes exceed
600 million. The exponent at 61 can take any value allowed by the balance. -/
theorem cofactor_at_most_three_primes_above_six_hundred_million {v : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v = 65*v) (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61)
    (small : v.primeFactors.card ≤ 8) :
    (v.primeFactors.filter (fun p => 600000000 < p)).card ≤ 3 := by
  by_contra! many
  obtain ⟨G, selected, four⟩ := exists_subset_card_eq (show 4 ≤ _ from many)
  have member {p} (hp : p ∈ G) := (mem_filter.mp (selected hp)).1
  have large {p} (hp : p ∈ G) : cutoff < p := (mem_filter.mp (selected hp)).2
  have m61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv h).2.2.2, hv.ne'⟩
  have away : 61 ∉ G := fun hp => (large hp).not_ge (by decide)
  let S := insert 61 G
  let R := v.primeFactors \ S
  let f := fun p => componentAbundancy p (v.factorization p)
  have fixed : S ⊆ v.primeFactors := insert_subset m61 (fun _ hp => member hp)
  have card : S.card = 5 := by simp only [S, card_insert_of_notMem away, four]
  have prodS : S.prod f = f 61 * G.prod f := prod_insert away
  have one (p : ℕ) : 1 ≤ f p := one_le_componentAbundancy _ _
  have nn (p : ℕ) := zero_le_one.trans (one p)
  have perm : ((R.sort).map f).prod = R.prod f :=
    ((R.sort_perm_toList (· ≤ ·)).map f).prod_eq.trans (prod_map_toList R f)
  have exactProd : (65/61 : ℚ) = S.prod f * ((R.sort).map f).prod := by
    rw [perm, mul_comm, prod_sdiff fixed]
    exact FortyOneThreeLarge.exact_product hv h
  have room : R.sort.length ≤ 3 := by
    rw [length_sort, show R.card = v.primeFactors.card - S.card from card_sdiff_of_subset fixed, card]
    omega
  have good {p} (hp : p ∈ R.sort) : p.Prime ∧ p%6=5 ∧ 4 ≤ v.factorization p ∧
      (v.factorization p%6=0 ∨ v.factorization p%6=4) := by
    obtain ⟨pm,free⟩ := mem_sdiff.mp ((R.mem_sort (· ≤ ·)).mp hp)
    have ne : p ≠ 61 := fun eq => free (eq ▸ mem_insert_self 61 G)
    obtain ⟨res,_,floor⟩ := FortyOneThreeLarge.basic_residues hv h hs pm ne
    exact ⟨Nat.prime_of_mem_primeFactors pm, res, floor, cofactor_exponents_mod_six hv h hs pm⟩
  have ceil {p} (pm : p ∈ v.primeFactors) : f p ≤ primeAbundancyLimit p := by
    have gt := (Nat.prime_of_mem_primeFactors pm).one_lt
    simpa only [f, primeAbundancyLimit, Nat.cast_sub gt.le, Nat.cast_one] using
      (componentAbundancy_lt_limit gt _).le
  have lower : val (lowH 61 4) ≤ S.prod f := by
    rw [prodS]
    have floor := (lowH_le (p := 61) (by decide) 4).trans
      ((componentAbundancy_strictMono (b := 61) (by decide)).monotone
        (FortyOneThreeLarge.four_le hv h hs m61))
    exact floor.trans (le_mul_of_one_le_right (nn 61) (one_le_prod₀ (fun p _ => one p)))
  have upper : S.prod f ≤ val upperEndpoint := by
    rw [prodS]
    have cap : G.prod f ≤ primeAbundancyLimit cutoff ^ 4 := calc
      _ ≤ ∏ _p ∈ G, primeAbundancyLimit cutoff := prod_le_prod₀ (fun p _ => nn p)
        (fun p hp => (ceil (member hp)).trans (primeAbundancyLimit_antitone (by decide) (large hp).le))
      _ = _ := by simp [four]
    have rounded : primeAbundancyLimit 61 * primeAbundancyLimit cutoff ^ 4 ≤ val upperEndpoint := by
      decide +kernel
    exact (mul_le_mul (ceil m61) cap (zero_le_one.trans (one_le_prod₀ (fun p _ => one p)))
      ((nn 61).trans (ceil m61))).trans rounded
  have rest : 0 ≤ (R.sort.map f).prod := perm ▸ zero_le_one.trans (one_le_prod₀ (fun p _ => one p))
  exact iCheck_sound (v.factorization ·) (sortedLT_sort R).pairwise
    (fun p hp => by have := (good hp).2.1; omega) (fun _ hp => good hp) rfl (grid room)
    ((mul_le_mul_of_nonneg_right lower rest).trans exactProd.ge)
    (exactProd.le.trans (mul_le_mul_of_nonneg_right upper rest))

theorem cofactor_at_most_three_primes_above_one_billion {v : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v = 65*v) (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61)
    (small : v.primeFactors.card ≤ 8) : (v.primeFactors.filter (fun p => 10^9 < p)).card ≤ 3 := by
  apply le_trans (card_le_card _) (cofactor_at_most_three_primes_above_six_hundred_million hv h hs small)
  intro p hp
  obtain ⟨pm,gt⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨pm, lt_trans (by decide : 600000000 < 10^9) gt⟩

end OddPerfect.FiveThirds
