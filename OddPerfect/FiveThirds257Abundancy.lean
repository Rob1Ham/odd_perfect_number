module

public import OddPerfect.FiveThirdsIntervalInput
public import OddPerfect.ChainAbundancy
import Mathlib.Tactic.NormNum.Prime

/-!
# The residual abundancy with six primes one modulo 257

BRANCH_MAP: A1.
Closure: rule out every exact-four candidate containing 257 and at most fourteen distinct prime divisors.

The first six eligible primes maximize the product of their limiting abundancies.
At most one additional prime would remain after reserving 131, 257 and 21491.
-/

public section
namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

set_option maxRecDepth 30000

private abbrev eligible : Finset ℕ := {9767, 17477, 26729, 34439, 43691, 45233}

/-- The finite check supplies a small proper divisor for every excluded
residue. Its domain indexes the progression one modulo 257. -/
private theorem eligible_below {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2)
    (h257 : p % 257 = 1) (hlt : p < 45233) : p ∈ eligible := by
  let composite (n : ℕ) := (List.range 158).any (fun j => decide (j+2 < n ∧ j+2 ∣ n))
  have tab : ∀ i : Fin 177, let n := 1+257*i.val
      n % 3 = 2 → n ∈ eligible ∨ composite n = true := by decide +kernel
  have shape : 1+257*(p/257) = p := by omega
  have row := tab ⟨p/257, by omega⟩
  change (1+257*(p/257)) % 3 = 2 → _ at row
  rw [shape] at row
  rcases row h3 with good | bad
  · exact good
  · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp bad
    obtain ⟨hlt', hd⟩ := of_decide_eq_true hj
    rcases hp.eq_one_or_self_of_dvd (j+2) hd with h | h <;> omega

private theorem six_prime_product {u : ℕ} {T : Finset ℕ}
    (hs : ∀ q ∈ u.primeFactors, q % 3 = 2)
    (hT : T ⊆ u.primeFactors.filter (fun q => q % 257 = 1)) (hcard : T.card = 6) :
    T.prod primeAbundancyLimit ≤ eligible.prod primeAbundancyLimit := by
  apply prod_primeAbundancyLimit_le_of_cut (b := 45233) (by decide)
  · have he : eligible.card = 6 := by decide
    omega
  · intro p hp
    obtain ⟨ht, hne⟩ := mem_sdiff.mp hp
    obtain ⟨hu, h257⟩ := mem_filter.mp (hT ht)
    by_contra! hlt
    exact hne (eligible_below (Nat.prime_of_mem_primeFactors hu) (hs p hu) h257 hlt)
  · intro p hp
    have hmem := (mem_sdiff.mp hp).1
    simp only [eligible, mem_insert, mem_singleton] at hmem
    omega

/-- After reserving 131, F and 21491, six further positions leave at most
one extra prime if the entire cofactor has at most ten distinct primes. -/
theorem residual_card_ge_eleven_of_six_targets {u F : ℕ} {cap : ℚ}
    (hu : u ≠ 0) (h : ResidualBalance u) (hF : F.Prime) (hd : F ∣ u)
    (hc : 6 ≤ (u.primeFactors.filter (fun p => p % F = 1)).card)
    (three : ({131,F,21491} : Finset ℕ).card = 3)
    (avoid : ∀ p ∈ ({131,F,21491} : Finset ℕ), p % F ≠ 1)
    (upper : ∀ T ⊆ u.primeFactors.filter (fun p => p % F = 1), T.card = 6 →
      T.prod primeAbundancyLimit ≤ cap)
    (num : primeAbundancyLimit 29 * cap * ({131,F,21491} : Finset ℕ).prod primeAbundancyLimit <
      (2950753 / 2815321 : ℚ)) : 11 ≤ u.primeFactors.card := by
  by_contra! small
  let reserved : Finset ℕ := {131,F,21491}
  change reserved.card = 3 at three
  obtain ⟨T, hT, six⟩ := exists_subset_card_eq hc
  have sixbound := upper T hT six
  obtain ⟨h131, h21491⟩ := FiveThirdsCofactor.residual_forced_primes h
  have hfixed : reserved ⊆ u.primeFactors := by
    intro p hp
    simp only [reserved, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide, h131, hu⟩
    · exact Nat.mem_primeFactors.mpr ⟨hF, hd, hu⟩
    · exact Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 21491), h21491, hu⟩
  let others := u.primeFactors \ reserved
  have hsub : T ⊆ others := by
    intro p hp
    obtain ⟨hp', hres⟩ := mem_filter.mp (hT hp)
    exact mem_sdiff.mpr ⟨hp', fun hm => avoid p hm hres⟩
  have tailcard : (others \ T).card ≤ 1 := by
    rw [card_sdiff_of_subset hsub]
    dsimp only [others]
    rw [card_sdiff_of_subset hfixed]
    omega
  have tailbound : (others \ T).prod primeAbundancyLimit ≤ primeAbundancyLimit 29 := by
    have hb := prod_primeAbundancyLimit_le_of_cut (b := 29) (by decide) (others \ T) {29}
      (by simpa using tailcard)
      (fun p hp => residual_prime_ge_twenty_nine hu h
        (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hp).1).1).1)
      (fun p hp => by
        have e := (mem_sdiff.mp hp).1
        simp only [mem_singleton] at e
        omega)
    simpa using hb
  have hlim := FactorBudget.abundancy_lt_prod_limits (m := u)
    ((by decide : 1 < 131).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) h131))
  have ratio : (sigma 1 u : ℚ) / u = (2950753 / 2815321 : ℚ) := by
    rw [div_eq_div_iff (by exact_mod_cast hu) (by norm_num)]
    exact_mod_cast (show sigma 1 u * 2815321 = 2950753*u by
      rw [Nat.mul_comm (sigma 1 u)]; exact h)
  rw [ratio, ← prod_sdiff (f := primeAbundancyLimit) hfixed] at hlim
  change _ < others.prod primeAbundancyLimit * reserved.prod primeAbundancyLimit at hlim
  rw [← prod_sdiff (f := primeAbundancyLimit) hsub] at hlim
  have nonneg (s : Finset ℕ) : 0 ≤ s.prod primeAbundancyLimit :=
    prod_nonneg fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcap := mul_le_mul_of_nonneg_right (mul_le_mul tailbound sixbound (nonneg T)
    (show 0 ≤ primeAbundancyLimit 29 from div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (nonneg reserved)
  exact (lt_irrefl _) ((hlim.trans_le hcap).trans num)

/-- Six primes one modulo 257 force at least eleven primes in the residual cofactor. -/
theorem residual_card_ge_eleven_of_257_class {u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hs : ∀ p ∈ u.primeFactors, p % 3 = 2) (hd : 257 ∣ u)
    (hc : 6 ≤ (u.primeFactors.filter (fun p => p % 257 = 1)).card) :
    11 ≤ u.primeFactors.card := by
  apply residual_card_ge_eleven_of_six_targets (cap := eligible.prod primeAbundancyLimit)
    hu h (by norm_num : Nat.Prime 257) hd hc (by decide)
  · simp only [mem_insert, mem_singleton]
    rintro p (rfl | rfl | rfl) <;> decide
  · exact fun _ hT six => six_prime_product hs hT six
  · decide +kernel

end OddPerfect.FiveThirds
