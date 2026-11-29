module

public import OddPerfect.FiveThirdsTwentyNineTrials
public import OddPerfect.FiveThirdsEightSecondPrimes
import all OddPerfect.FiveThirdsEightPrefixInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite interval checks when the least prime is 29

BRANCH_MAP: A1.
Closure: 38 fixed pairs remain after reserving the largest prime.
Each check covers every exponent and all three subsequent bases. The pair
(29, 251) requires tighter starting bounds at the last-prime interval.
-/
public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

/-- Values outside the listed rows use one tail starting at the first
permitted exponent. A larger scale separates additional small exponents. -/
@[expose] def scale29 (b p : ℕ) : ℕ :=
  if p>6197 then 1 else
  let exact8 : List ℕ := match b with
    | 251 => [5231]
    | 257 => [257]
    | 263 => [263]
    | 281 => [1619]
    | 311 => [311]
    | 347 => [347]
    | 359 => [359,719]
    | 383 => [383,641]
    | 419 => [419]
    | 443 => [443,521]
    | 467 => [467]
    | _ => []
  let exact6 : List ℕ := match b with
    | 251 => [5237,5261,5273,5279,5297,5309,5351,5381,5471,6197]
    | 257 => [3527,3533,3539,3557,3581,3593,3617,3659,3671,4517]
    | 263 => [2687,2693,2699,2711,2729,2741,2879,2963,3011,3119,4721]
    | 269 => [2207,2213,2243,2549]
    | 293 => [293,1319]
    | 311 => [1097,1427,3821]
    | 317 => [1013,1163]
    | 347 => [809,857]
    | 353 => [353]
    | 359 => [743]
    | 401 => [683]
    | 419 => [563,569,593]
    | 431 => [557,569]
    | 449 => [593]
    | 461 => [503]
    | 467 => [503]
    | 479 => [479]
    | 503 => [503,593]
    | 593 => [593,683]
    | _ => []
  if b=251 && p=29 then p^20 else if exact8.contains p then p^8
  else if exact6.contains p then p^6 else 1

@[expose] def choose29 (b p : ℕ) := picks pairTrials29 (scale29 b p) p

@[expose] def lower251 : Ratio := ⟨9614865524900501110421693923920177821597,10^40⟩
@[expose] def upper251 : Ratio := ⟨9614865524900501110421693923921139317907,10^40⟩

/-- The numerical question for a single known second prime. -/
@[expose] def pairCheck29 (b : ℕ) : Bool :=
  prefixCheck (choose29 b) b 3 [29,b] (if b=251 then lower251 else prefixLower)
    (if b=251 then upper251 else prefixUpper)

private theorem tight_bounds {u P : ℕ} (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P) :
    lower251.value * H (u.factorization ·) (freeBases u P) < 1 ∧
    1 < upper251.value * H (u.factorization ·) (freeBases u P) := by
  have hraw := freeBases_product_bounds_sixteen hu hsq h hs hP (by decide : 21491<10^31) hbig
  have hlow : lower251.value ≤ lower.value := by decide +kernel
  have hupp : upper.value ≤ upper251.value := by decide +kernel
  have ln : lower.value = (2815321/2950753:ℚ) * (componentAbundancy 131 16 * componentAbundancy 21491 28) := by
    rw [lower,mult,mult,finite,finite,geometric_value (by decide),geometric_value (by decide)]
    change (2815321/2950753:ℚ)*_ * _ = _
    ring
  have un : upper.value = (2815321/2950753:ℚ) * (primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit (10^31)) := by
    rw [upper,mult,mult,mult]
    change (2815321/2950753:ℚ) * primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
        primeAbundancyLimit (10^31) = _
    ring
  constructor
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlow (nn _ _))
    rw [ln]
    linarith only [hraw.1]
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hupp (nn _ _))
    rw [un]
    linarith only [hraw.2]

private theorem tight_exclusion {u P a b : ℕ} {xs trials : List ℕ} {scale : ℕ → ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hfree : freeBases u P = a::b::xs) (hlen : xs.length=3) (ha : a≤131)
    (ht : ∀ q ∈ trials, q.Prime ∧ q≠13 ∧ q≠61 ∧ (q<a ∨ q%3=1))
    (hc : prefixCheck (fun p => picks trials (scale p) p) b 3 [a,b] lower251 upper251) : False := by
  have hpair := freeBases_sorted u P
  rw [hfree,List.pairwise_cons,List.pairwise_cons] at hpair
  have adm := freeBases_admissible (P:=P) hu hsq h hs
  rw [hfree] at adm
  have hmin (q : ℕ) (hq : q∈u.primeFactors) : a≤q := by
    by_cases h₁ : q=131
    · omega
    by_cases h₂ : q=21491
    · omega
    by_cases h₃ : q=P
    · omega
    have hm : q ∈ freeBases u P := mem_freeBases.mpr ⟨hq,h₁,h₂,h₃⟩
    rw [hfree,List.mem_cons] at hm
    rcases hm with rfl|hm
    · rfl
    · exact (hpair.1 q hm).le
  have cover {p : ℕ} (hp : p∈a::b::xs) :=
    picks_cover (trials:=trials) (scale:=scale p) (show 1<p by have H := (adm p hp).1; omega)
      (adm p hp).2.2.2.2.2.1 (adm p hp).2.2.2.2.2.2.1
      (permits_actual hu h hs hmin (mem_freeBases.mp (hfree ▸ hp)).1 ht)
  have hj := tight_bounds hu hsq h hs hP hbig
  rw [hfree] at hj
  apply prefix_excluded hc hlen hpair.2.2 hpair.2.1 _ (fun _ hp => cover hp)
    (by decide) (by decide) hj.1 hj.2
  intro p hp
  obtain ⟨v₁,v₂,v₃,v₄,v₅,v₆,_⟩ := adm p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
  exact ⟨v₁,v₂,v₃,v₄,v₅,by omega⟩

/-- A successful fixed-pair check excludes every list with that prefix. -/
theorem twenty_nine_no_pair_of_check {u P b : ℕ} {xs : List ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors)
    (hbig : 10^31<P) (hlen : xs.length=3) (hc : pairCheck29 b=true) :
    freeBases u P ≠ 29::b::xs := by
  intro hf
  by_cases hh : b=251
  · simp only [pairCheck29,hh,ite_true] at hc
    subst b
    exact tight_exclusion hu hsq h hs hP hbig hf hlen (by decide) pair_trials_29_allowed hc
  · simp only [pairCheck29,hh,ite_false] at hc
    exact two_prime_exclusion hu hsq h hs hP hbig hf hlen (by decide) pair_trials_29_allowed hc

/-- The finite set covered by the independent exact integer replay. -/
@[expose] def secondPrimes29 : List ℕ := (List.range' 251 450).filter
  (fun p => decide p.Prime && p%6==5)

/-- No unknown prime or exponent remains in the additional Boolean hypothesis. -/
theorem twenty_nine_excluded_of_finite_check {u P b c d x : ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q∈u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (bc : b<c) (cd : c<d) (dx : d<x) (hc : secondPrimes29.all pairCheck29=true) :
    freeBases u P≠[29,b,c,d,x] := by
  intro hf
  have ⟨bl,bu⟩ := (eight_second_prime_options hu hsq h hs hP hbig hf bc cd dx).1 rfl
  have adm := freeBases_admissible (P:=P) hu hsq h hs b (by simp [hf])
  have hb : b∈secondPrimes29 := by
    simp only [secondPrimes29,List.mem_filter,List.mem_range'_1,Bool.and_eq_true,decide_eq_true_eq,
      beq_iff_eq]
    exact ⟨⟨bl,by omega⟩,adm.2.1,adm.2.2.1⟩
  exact twenty_nine_no_pair_of_check (xs:=[c,d,x]) hu hsq h hs hP hbig rfl
    (List.all_eq_true.mp hc b hb) hf

end OddPerfect.FiveThirds.EightTerminal
