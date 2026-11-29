module

public import OddPerfect.FiveThirdsLength53Intervals
import all OddPerfect.FiveThirdsLength53Intervals

/-!
# Abundancy intervals at 41 with three large prime factors

BRANCH_MAP: A1.
Closure: Under at most eight cofactor primes, 41 is incompatible with three
distinct primes above 10^18 in the eleven-prime family.
-/

public section
namespace OddPerfect.FiveThirds
open Length53Intervals

namespace FortyOneIntervals

/-- Each cap bounds the next base by the upper product of all unfilled
positions. The last position uses the exact crossing modulo six. -/
private def prefixCheck (floor : ℕ → ℕ) (prev : ℕ) (lo hi : ℚ) : List (ℕ → ℕ) → Bool
  | [] => decide (T < lo) || (decide (hi < T) && lastCheck prev lo hi)
  | bound :: rest =>
    let cap := bound prev
    decide (T < lo) || (decide (hi < T) && decide (1 < cap) &&
      decide (hi * H cap ^ (rest.length+2) < T) &&
      (eligible (prev+1) cap).all (fun p =>
        prefixCheck floor p (lo * I p (floor p)) (hi * H p) rest))

private theorem above_impossible {xs : List ℕ} {e : ℕ → ℕ} {lo : ℚ} (hn : 0 ≤ lo)
    (above : T < lo) (lower : lo * prodI e xs ≤ T) : False :=
  above.not_ge ((le_mul_of_one_le_right hn (prod_one_le e xs)).trans lower)

private theorem prefix_sound (floor : ℕ → ℕ) (limits : List (ℕ → ℕ))
    {e : ℕ → ℕ} {xs : List ℕ} {prev : ℕ} {lo hi : ℚ}
    (hp : 1 < prev) (hl : 0 ≤ lo) (hu : 0 ≤ hi)
    (sorted : xs.Pairwise (· < ·)) (greater : ∀ p ∈ xs, prev < p)
    (good : ∀ p ∈ xs, p%6=5 ∧ p%5≠0 ∧ 4 ≤ e p ∧ floor p ≤ e p)
    (len : xs.length ≤ limits.length+1)
    (cert : prefixCheck floor prev lo hi limits = true)
    (lower : lo * prodI e xs ≤ T) (upper : T ≤ hi * prodI e xs) : False := by
  induction limits generalizing xs prev lo hi with
  | nil =>
    simp only [prefixCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
    rcases cert with above | ⟨small,last⟩
    · exact above_impossible hl above lower
    cases xs with
    | nil => exact small.not_ge (by simpa only [prodI,List.map_nil,List.prod_nil,mul_one] using upper)
    | cons p tail =>
      have empty : tail = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons,List.length_nil] at len
        omega
      subst tail
      obtain ⟨res,_,he,_⟩ := good p List.mem_cons_self
      exact last_sound hp (greater p List.mem_cons_self) res he hl hu last
        (by simpa only [prodI,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using lower)
        (by simpa only [prodI,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using upper)
  | cons bound rest ih =>
    simp only [prefixCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
    rcases cert with above | ⟨⟨⟨small,cap_gt⟩,cut⟩,rows⟩
    · exact above_impossible hl above lower
    cases xs with
    | nil => exact small.not_ge (by simpa only [prodI,List.map_nil,List.prod_nil,mul_one] using upper)
    | cons p tail =>
      have order := List.pairwise_cons.mp sorted
      obtain ⟨res,mod5,_,height⟩ := good p List.mem_cons_self
      have increasing := greater p List.mem_cons_self
      have limit : p < bound prev := by
        by_contra! ge
        have allLarge (x) (hx : x ∈ p::tail) : bound prev ≤ x := by
          rcases List.mem_cons.mp hx with rfl | mem
          · exact ge
          · exact ge.trans (order.1 x mem).le
        apply cut.not_ge
        exact upper.trans (mul_le_mul_of_nonneg_left
          (prod_cap cap_gt allLarge (by simpa only [List.length_cons,Nat.add_assoc] using len)) hu)
      have row := List.all_eq_true.mp rows p (mem_eligible (by omega) limit res mod5)
      have pgt := hp.trans increasing
      have tail_pos := zero_le_one.trans (prod_one_le e tail)
      obtain ⟨lo',hi'⟩ := prefix_bounds pgt height hl hu tail_pos lower upper
      exact ih pgt (mul_nonneg hl (zero_le_one.trans (one_le_componentAbundancy ..)))
        (mul_nonneg hu (zero_le_one.trans ((one_le_componentAbundancy p 4).trans (upper_base pgt le_rfl _))))
        order.2 order.1 (fun q hq => good q (List.mem_cons_of_mem _ hq))
        (by simp only [List.length_cons] at len; omega) row lo' hi'

private abbrev floorAt (p : ℕ) := if p = 47 ∨ p = 53 then 10 else 4
private abbrev low : ℚ := 10420833333279825 / 10^16
private abbrev high : ℚ := 10420833333333334 / 10^16
private abbrev lowFifth : ℚ := 1042085122033 / 10^12
private abbrev highFifth : ℚ := 1042085132262 / 10^12
private def secondCap (a : ℕ) : ℕ := if a ≤ 47 then 2560 else if a ≤ 59 then 625 else 256

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 80000 in
private theorem checked :
    prefixCheck floorAt 4 low high [fun _ => 140, secondCap] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem checked_fifth :
    prefixCheck (fun _ => 4) 4 lowFifth highFifth [fun _ => 100] = true := by decide +kernel

end FortyOneIntervals
open FortyOneIntervals

/-- With exponent at least six at 41, the three remaining positions cannot
supply the required abundancy. The last prime has no assumed upper bound. -/
theorem forty_one_three_large_intervals {xs : List ℕ} (e : ℕ → ℕ)
    (hsort : xs.Pairwise (· < ·))
    (hgood : ∀ p ∈ xs, p%6=5 ∧ p%5≠0 ∧ 4≤e p ∧ ((p=47 ∨ p=53) → 10≤e p))
    (hlen : xs.length ≤ 3)
    (hlo : componentAbundancy 61 106 * componentAbundancy 41 6 *
      (xs.map (fun p => componentAbundancy p (e p))).prod ≤ (65/61:ℚ))
    (hhi : (65/61:ℚ) ≤ primeAbundancyLimit 61 * primeAbundancyLimit 41 *
      (primeAbundancyLimit (10^18))^3 * (xs.map (fun p => componentAbundancy p (e p))).prod) :
    False := by
  have low_le : low ≤ I 61 106 * I 41 6 :=
    (by decide +kernel : low ≤ I 61 12 * I 41 6).trans (mul_le_mul_of_nonneg_right
      ((componentAbundancy_strictMono (by decide : 0<61)).monotone (by decide : 12≤106))
      (zero_le_one.trans (one_le_componentAbundancy ..)))
  have high_le : H 61 * H 41 * (H (10^18))^3 ≤ high := by decide +kernel
  have hr := zero_le_one.trans (prod_one_le e xs)
  apply prefix_sound floorAt [fun _ => 140, secondCap] (by decide) (by decide +kernel) (by decide +kernel) hsort
    (fun p hp => by have := (hgood p hp).1; omega) _ hlen checked
    ((mul_le_mul_of_nonneg_right low_le hr).trans hlo) (hhi.trans (mul_le_mul_of_nonneg_right high_le hr))
  intro p hp
  obtain ⟨res,mod5,height,extra⟩ := hgood p hp
  refine ⟨res,mod5,height,?_⟩
  by_cases special : p=47 ∨ p=53
  · simpa only [floorAt, ite_eq_left special] using extra special
  · simpa only [floorAt, ite_eq_right special] using height

/-- At exponent four, reserving the length-five output 579281 leaves only two
positions, and every admissible ordered pair misses the required ratio. -/
theorem forty_one_fifth_three_large_intervals {xs : List ℕ} (e : ℕ → ℕ)
    (hsort : xs.Pairwise (· < ·))
    (hgood : ∀ p ∈ xs, p%6=5 ∧ p%5≠0 ∧ 4≤e p)
    (hlen : xs.length ≤ 2)
    (hlo : componentAbundancy 61 4 * componentAbundancy 41 4 * componentAbundancy 579281 4 *
      (xs.map (fun p => componentAbundancy p (e p))).prod ≤ (65/61:ℚ))
    (hhi : (65/61:ℚ) ≤ primeAbundancyLimit 61 * primeAbundancyLimit 41 *
      primeAbundancyLimit 579281 * (primeAbundancyLimit (10^18))^3 *
      (xs.map (fun p => componentAbundancy p (e p))).prod) : False := by
  have low_le : lowFifth ≤ I 61 4 * I 41 4 * I 579281 4 := by decide +kernel
  have high_le : H 61 * H 41 * H 579281 * (H (10^18))^3 ≤ highFifth := by decide +kernel
  have hr := zero_le_one.trans (prod_one_le e xs)
  exact prefix_sound (fun _ => 4) [fun _ => 100] (by decide) (by decide +kernel) (by decide +kernel) hsort
    (fun p hp => by have := (hgood p hp).1; omega)
    (fun p hp => ⟨(hgood p hp).1,(hgood p hp).2.1,(hgood p hp).2.2,(hgood p hp).2.2⟩)
    hlen checked_fifth ((mul_le_mul_of_nonneg_right low_le hr).trans hlo)
    (hhi.trans (mul_le_mul_of_nonneg_right high_le hr))

end OddPerfect.FiveThirds
