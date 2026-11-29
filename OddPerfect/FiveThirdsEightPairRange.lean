module

public import OddPerfect.FiveThirdsEightPrefixInterval
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Third-prime cutoffs with two fixed free primes

BRANCH_MAP: A1.
Closure: exclude an initial pair conditionally on a lower bound for all
subsequent free bases, so independent ranges can be certified.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open ArithmeticFunction SpoofBox IntervalCheck

private abbrev H (e : ℕ → ℕ) (ps : List ℕ) := (ps.map fun p => componentAbundancy p (e p)).prod
private theorem nn (e : ℕ → ℕ) (ps : List ℕ) : 0 ≤ H e ps := by
  apply List.prod_nonneg
  intro q hq
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
  exact zero_le_one.trans (one_le_componentAbundancy p _)

private theorem mult (x y : Ratio) : (mulR x y).value = x.value*y.value := by
  simp only [mulR, Ratio.value, Nat.cast_mul, div_mul_div_comm]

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
theorem two_prime_exclusion_after {u P a b last : ℕ} {xs trials : List ℕ} {scale : ℕ → ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hfree : freeBases u P = a::b::xs) (hlen : xs.length=3) (ha : a≤131)
    (ht : ∀ q ∈ trials, q.Prime ∧ q≠13 ∧ q≠61 ∧ (q<a ∨ q%3=1))
    (hfrom : ∀ p∈xs,last<p)
    (hc : prefixCheck (fun p => picks trials (scale p) p) last 3 [a,b] prefixLower prefixUpper) : False := by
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
  let e := u.factorization
  let T := H (u.factorization ·) xs
  have tail_pos : 0≤T := nn _ _
  have prefix_pos : 0≤componentAbundancy b (e b)*T :=
    mul_nonneg (zero_le_one.trans (one_le_componentAbundancy _ _)) tail_pos
  have peelLo {lo : Ratio} {v rest : ℚ} {z : Ratio} (hval : z.value≤v)
      (hp : 0≤rest) (orig : lo.value*(v*rest)<1) : (mulR lo z).value*rest<1 := by
    rw [mult,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hval hp)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_lt orig
  have peelHi {hi : Ratio} {v rest : ℚ} {z : Ratio} (hval : v≤z.value)
      (hp : 0≤rest) (orig : 1<hi.value*(v*rest)) : 1<(mulR hi z).value*rest := by
    rw [mult,mul_assoc]
    exact orig.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hval hp)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  obtain ⟨za,ma,da₁,da₂,la,ua⟩ := cover (p:=a) List.mem_cons_self
  obtain ⟨zb,mb,db₁,db₂,lb,ub⟩ := cover (p:=b) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc₁ := List.all_eq_true.mp hc za ma
  have hc₂ := List.all_eq_true.mp hc₁ zb mb
  change lastSlotCheck _ (fun _ => false) 3 last (mulR (mulR prefixLower za.1) zb.1)
    (mulR (mulR prefixUpper za.2) zb.2) [] = true at hc₂
  rw [lastSlotCheck_eq] at hc₂
  have hall (p : ℕ) (hp : p∈xs) : 29≤p ∧ p.Prime ∧ p%6=5 ∧ p≠131 ∧ p≠21491 ∧ 1≤e p := by
    obtain ⟨v₁,v₂,v₃,v₄,v₅,v₆,_⟩ := adm p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    exact ⟨v₁,v₂,v₃,v₄,v₅,by dsimp [e]; omega⟩
  have bad := partial_index_certificate hc₂ hlen hpair.2.2 hfrom hall
    (fun _ hp => cover (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<prefixLower.den) da₁) db₁)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<prefixUpper.den) da₂) db₂)
    (peelLo lb tail_pos (peelLo la prefix_pos hj.1)) (peelHi ub tail_pos (peelHi ua prefix_pos hj.2))
  contradiction

end OddPerfect.FiveThirds.EightTerminal
