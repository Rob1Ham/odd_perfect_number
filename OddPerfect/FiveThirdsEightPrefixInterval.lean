module

public import OddPerfect.FiveThirdsEightTerminal
public import OddPerfect.FiveThirdsIntervalLast
public import OddPerfect.FiveThirdsIntervalFrontier
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preassigned leading primes in the eight-prime residual search

BRANCH_MAP: A1.
Closure: a certificate for the three unknown free primes excludes its chosen
first two bases, using outward bounds on both fixed-prime contributions.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open ArithmeticFunction SpoofBox IntervalCheck

/-- Enumerate only exponent intervals on the preassigned prime prefix. -/
@[expose] def prefixCheck (pick : ℕ → List (Ratio × Ratio)) (last n : ℕ) :
    List ℕ → Ratio → Ratio → Bool
  | [],lo,hi => lastSlotCheck pick (fun _ => false) n last lo hi []
  | p::ps,lo,hi => (pick p).all fun z => prefixCheck pick last n ps (mulR lo z.1) (mulR hi z.2)

/-- The finite starting states after the known bases have been accounted for. -/
@[expose] def prefixFrames (pick : ℕ → List (Ratio × Ratio)) (last : ℕ) :
    List ℕ → Ratio → Ratio → List Frame
  | [],lo,hi => [frame last lo hi []]
  | p::ps,lo,hi => (pick p).flatMap fun z => prefixFrames pick last ps (mulR lo z.1) (mulR hi z.2)

/-- A verified frontier may start after any preassigned prefix. -/
theorem prefixCheck_eq (pick : ℕ → List (Ratio × Ratio)) (last n : ℕ)
    (pre : List ℕ) (lo hi : Ratio) :
    prefixCheck pick last n pre lo hi = (prefixFrames pick last pre lo hi).all
      (frameCheck pick (fun _ => false) n) := by
  induction pre generalizing lo hi with
  | nil => simp [prefixCheck,prefixFrames,frameCheck,frame,frameLower,frameUpper,lastSlotCheck_eq]
  | cons p ps ih => simp only [prefixCheck,prefixFrames,List.all_flatMap,ih]

private abbrev H (e : ℕ → ℕ) (ps : List ℕ) := (ps.map fun p => componentAbundancy p (e p)).prod
private theorem nn (e : ℕ → ℕ) (ps : List ℕ) : 0 ≤ H e ps := by
  apply List.prod_nonneg
  intro q hq
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
  exact zero_le_one.trans (one_le_componentAbundancy p _)

private theorem mult (x y : Ratio) : (mulR x y).value = x.value*y.value := by
  simp only [mulR, Ratio.value, Nat.cast_mul, div_mul_div_comm]

private abbrev valid (pick : ℕ → List (Ratio × Ratio)) (e : ℕ → ℕ) (p : ℕ) :=
  ∃ z ∈ pick p, 0<z.1.den ∧ 0<z.2.den ∧
    z.1.value ≤ componentAbundancy p (e p) ∧ componentAbundancy p (e p) ≤ z.2.value

private theorem prefix_excluded {pick : ℕ → List (Ratio × Ratio)} {e : ℕ → ℕ} {lo hi : Ratio}
    {pre xs : List ℕ} {last n : ℕ} (hc : prefixCheck pick last n pre lo hi)
    (hlen : xs.length=n) (hs : xs.Pairwise (·<·)) (hb : ∀p∈xs,last<p)
    (had : ∀ p∈xs,29≤p ∧ p.Prime ∧ p%6=5 ∧ p≠131 ∧ p≠21491 ∧ 1≤e p)
    (hcover : ∀ p∈pre++xs, valid pick e p)
    (ld : 0<lo.den) (ud : 0<hi.den)
    (hlo : lo.value*H e (pre++xs) < 1) (hhi : 1 < hi.value*H e (pre++xs)) : False := by
  induction pre generalizing lo hi with
  | nil =>
    simp only [List.nil_append] at hcover hlo hhi
    rw [prefixCheck,lastSlotCheck_eq] at hc
    have h := partial_index_certificate hc hlen hs hb had hcover ld ud hlo hhi
    contradiction
  | cons p pre ih =>
    have hh := hcover p (by simp)
    obtain ⟨z,hz,zd₁,zd₂,zl,zu⟩ := hh
    have Hc := List.all_eq_true.mp hc z hz
    apply ih Hc (fun q hq => hcover q (List.mem_cons_of_mem _ hq))
      (Nat.mul_pos ld zd₁) (Nat.mul_pos ud zd₂)
    · rw [mult,mul_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right zl (nn _ _)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hlo
    · rw [mult,mul_assoc]
      exact lt_of_lt_of_le hhi (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right zu (nn _ _)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

/-- Rounded rational bounds on the fixed 131, 21491 and distinguished components. -/
@[expose] def prefixLower : Ratio := ⟨961486552490050111042169,10^24⟩

@[expose] def prefixUpper : Ratio := ⟨961486552490050111042170,10^24⟩

private theorem full_bounds {u P : ℕ} (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P) :
    prefixLower.value * H (u.factorization ·) (freeBases u P) < 1 ∧
    1 < prefixUpper.value * H (u.factorization ·) (freeBases u P) := by
  have hraw := freeBases_product_bounds_sixteen hu hsq h hs hP (by decide : 21491<10^31) hbig
  have hlow : prefixLower.value ≤ lower.value := by decide +kernel
  have hupp : upper.value ≤ prefixUpper.value := by decide +kernel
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

/-- Test the remaining three unknown bases after fixing the first two primes. -/
theorem two_prime_exclusion {u P a b : ℕ} {xs trials : List ℕ} {scale : ℕ → ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hfree : freeBases u P = a::b::xs) (hlen : xs.length=3) (ha : a≤131)
    (ht : ∀ q ∈ trials, q.Prime ∧ q≠13 ∧ q≠61 ∧ (q<a ∨ q%3=1))
    (hc : prefixCheck (fun p => picks trials (scale p) p) b 3 [a,b] prefixLower prefixUpper) : False := by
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
  have hj := full_bounds hu hsq h hs hP hbig
  rw [hfree] at hj
  apply prefix_excluded hc hlen hpair.2.2 hpair.2.1 _ (fun _ hp => cover hp)
    (by decide) (by decide) hj.1 hj.2
  intro p hp
  obtain ⟨v₁,v₂,v₃,v₄,v₅,v₆,_⟩ := adm p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
  exact ⟨v₁,v₂,v₃,v₄,v₅,by omega⟩

end OddPerfect.FiveThirds.EightTerminal
