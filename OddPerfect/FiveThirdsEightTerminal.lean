module

public import OddPerfect.FiveThirdsIntervalInput
public import OddPerfect.FiveThirdsIntervalCover
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponent intervals for a fixed least base in the eight-prime case

BRANCH_MAP: A1.
Closure: a verified interval search excludes all five-prime free lists with the
chosen least base whenever the distinguished prime exceeds ten to the thirty-first power.
-/

public section

namespace OddPerfect.FiveThirds.EightTerminal
open ArithmeticFunction SpoofBox

/-- Finite trial divisors can remove exact exponents before forming intervals. -/
@[expose] def permits (trials : List ℕ) (p e : ℕ) : Bool :=
  if 2000 < p then true else
    let s := (p^(e+1)-1)/(p-1)
    trials.all fun q => s % q != 0

@[expose] def nextExp (f : ℕ) : ℕ := if f%6=4 then f+2 else f+4

/-- Exponents 0 and 4 modulo 6 in increasing order. The first retained exponent
with a sufficiently small error contributes one interval for the rest. -/
@[expose] def refine (trials : List ℕ) (scale p : ℕ) : ℕ → ℕ → List (Ratio × Ratio)
  | 0, f => [(Ratio.geometric p f, Ratio.limit p)]
  | n+1, f =>
    if permits trials p f then
      if scale ≤ p^(f+1) then [(Ratio.geometric p f, Ratio.limit p)]
      else (Ratio.geometric p f, Ratio.geometric p f) :: refine trials scale p n (nextExp f)
    else refine trials scale p n (nextExp f)

@[expose] def picks (trials : List ℕ) (scale p : ℕ) := refine trials scale p 7 4

theorem permits_actual {u p a : ℕ} {trials : List ℕ} (hu : u ≠ 0)
    (h : ResidualBalance u) (hs : ∀ z ∈ u.primeFactors, z%3=2)
    (ha : ∀ z ∈ u.primeFactors, a ≤ z) (hp : p ∈ u.primeFactors)
    (ht : ∀ q ∈ trials, q.Prime ∧ q ≠ 13 ∧ q ≠ 61 ∧ (q<a ∨ q%3=1)) :
    permits trials p (u.factorization p) = true := by
  have prime := Nat.prime_of_mem_primeFactors hp
  unfold permits
  split
  · rfl
  · apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨hq1,hq2,hq3,hq4⟩ := ht q hq
    have H := residual_no_forbidden_output hu h hs ha hp hq1 hq2 hq3 hq4
    rw [sigma_one_apply_prime_pow prime, Nat.geomSum_eq prime.two_le] at H
    exact bne_iff_ne.mpr fun hz => H (Nat.dvd_of_mod_eq_zero hz)

private def Covers (p e : ℕ) (opts : List (Ratio × Ratio)) : Prop :=
  ∃ z ∈ opts, 0 < z.1.den ∧ 0 < z.2.den ∧ z.1.value ≤ componentAbundancy p e ∧
    componentAbundancy p e ≤ z.2.value

private theorem refine_covers {trials : List ℕ} {scale p e : ℕ} (hp : 1<p)
    (he : e%6=0 ∨ e%6=4) (hok : permits trials p e) (n f : ℕ)
    (hf : f%6=0 ∨ f%6=4) (hle : f≤e) : Covers p e (refine trials scale p n f) := by
  have den (a : ℕ) : 0 < (Ratio.geometric p a).den :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp) (pow_pos (by omega) _)
  have tail {a : ℕ} (H : a ≤ e) : Covers p e [(Ratio.geometric p a, Ratio.limit p)] := by
    refine ⟨(Ratio.geometric p a,Ratio.limit p),List.mem_cons_self,den _,Nat.sub_pos_of_lt hp,?_,?_⟩
    · rw [geometric_value hp]
      exact (componentAbundancy_strictMono (by omega)).monotone H
    · simpa [Ratio.value,Ratio.limit,Nat.cast_sub hp.le] using (componentAbundancy_lt_limit hp e).le
  induction n generalizing f with
  | zero => exact tail hle
  | succ n ih =>
    have next_res : nextExp f%6=0 ∨ nextExp f%6=4 := by unfold nextExp; split <;> omega
    have gap (hne : f ≠ e) : nextExp f ≤ e := by unfold nextExp; split <;> omega
    rw [refine]
    split
    · split
      · exact tail hle
      · by_cases hsame : f=e
        · subst f
          exact ⟨(Ratio.geometric p e,Ratio.geometric p e),List.mem_cons_self,den _,den _, (geometric_value hp _).le,(geometric_value hp _).ge⟩
        · obtain ⟨z,hz,H⟩ := ih (nextExp f) next_res (gap hsame)
          exact ⟨z,List.mem_cons_of_mem _ hz,H⟩
    · rename_i hv
      exact ih (nextExp f) next_res (gap fun hfe => hv (hfe ▸ hok))

theorem picks_cover {trials : List ℕ} {scale p e : ℕ} (hp : 1<p)
    (he : 4≤e) (hr : e%6=0 ∨ e%6=4) (hok : permits trials p e) :
    ∃ z ∈ picks trials scale p, 0 < z.1.den ∧ 0 < z.2.den ∧
      z.1.value ≤ componentAbundancy p e ∧ componentAbundancy p e ≤ z.2.value :=
  refine_covers hp hr hok 7 4 (by decide) he

open IntervalCheck

@[expose] def normal : Ratio := ⟨2815321,2950753⟩
@[expose] def lower : Ratio := mulR (mulR normal (finite 131 16)) (finite 21491 28)
@[expose] def upper : Ratio := mulR (mulR (mulR normal (up 131)) (up 21491)) (up (10^31))

/-- An explicit head allows one finite check for each of its exponent intervals. -/
@[expose] def frontCheckAfter (trials : List ℕ) (scale a last : ℕ) : Bool :=
  let pick := picks trials scale
  (pick a).all fun z =>
    partialIndexCheck pick (fun _ => false) 4 last (mulR lower z.1) (mulR upper z.2) []

@[expose] def frontCheck (trials : List ℕ) (scale a : ℕ) : Bool :=
  frontCheckAfter trials scale a a

private theorem mul_value (a b : Ratio) : (mulR a b).value = a.value*b.value := by
  simp only [mulR, Ratio.value, Nat.cast_mul, div_mul_div_comm]

private theorem lower_value : lower.value =
    (2815321/2950753:ℚ) * (componentAbundancy 131 16 * componentAbundancy 21491 28) := by
  rw [lower,mul_value,mul_value,finite,finite,geometric_value (by decide),geometric_value (by decide)]
  change (2815321/2950753:ℚ) * _ * _ = _
  ring

private theorem upper_value : upper.value = (2815321/2950753:ℚ) *
    (primeAbundancyLimit 131 * primeAbundancyLimit 21491 * primeAbundancyLimit (10^31)) := by
  rw [upper,mul_value,mul_value,mul_value]
  change (2815321/2950753:ℚ) * primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit (10^31) = _
  ring

/-- Specialize the exact free-factor product to an externally checked head and trial list. -/
theorem front_excluded_after {u P a last : ℕ} {xs trials : List ℕ} {scale : ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P ∈ u.primeFactors) (hbig : 10^31 < P)
    (hxs : freeBases u P = a :: xs) (hlen : xs.length=4) (ha : a≤131)
    (ht : ∀ q ∈ trials, q.Prime ∧ q ≠ 13 ∧ q ≠ 61 ∧ (q<a ∨ q%3=1))
    (hfrom : ∀ p ∈ xs, last < p) (hcheck : frontCheckAfter trials scale a last) : False := by
  have hpair := freeBases_sorted u P
  rw [hxs,List.pairwise_cons] at hpair
  have adm := freeBases_admissible (P:=P) hu hsq h hs
  rw [hxs] at adm
  have hmin (q : ℕ) (hq : q ∈ u.primeFactors) : a≤q := by
    by_cases h₁ : q=131
    · omega
    by_cases h₂ : q=21491
    · omega
    by_cases h₃ : q=P
    · omega
    have hm : q ∈ freeBases u P := mem_freeBases.mpr ⟨hq,h₁,h₂,h₃⟩
    rw [hxs,List.mem_cons] at hm
    rcases hm with rfl | ht
    · rfl
    · exact (hpair.1 q ht).le
  have cover {p : ℕ} (hp : p ∈ a::xs) :=
    picks_cover (trials:=trials) (scale:=scale)
      (show 1<p by have H := (adm p hp).1; omega)
      (adm p hp).2.2.2.2.2.1 (adm p hp).2.2.2.2.2.2.1
      (permits_actual hu h hs hmin (mem_freeBases.mp (hxs ▸ hp)).1 ht)
  obtain ⟨z,hz,zd₁,zd₂,zlo,zhi⟩ := cover (List.mem_cons_self ..)
  have hh := List.all_eq_true.mp hcheck z hz
  have hall (p : ℕ) (hp : p ∈ xs) : 29 ≤ p ∧ p.Prime ∧ p%6=5 ∧ p≠131 ∧ p≠21491 ∧
      1 ≤ u.factorization p := by
    obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := adm p (List.mem_cons_of_mem _ hp)
    exact ⟨h1,h2,h3,h4,h5,by omega⟩
  have hcert := partial_index_certificate hh hlen hpair.2 hfrom hall
    (fun _ hp => cover (List.mem_cons_of_mem _ hp))
    (Nat.mul_pos (by decide : 0<lower.den) zd₁) (Nat.mul_pos (by decide : 0<upper.den) zd₂)
  have hb := freeBases_product_bounds_sixteen hu hsq h hs hP (by decide : 21491 < 10^31) hbig
  dsimp only at hb
  rw [hxs,List.map_cons,List.prod_cons] at hb
  let H := (xs.map fun p => componentAbundancy p (u.factorization p)).prod
  have pos : 0 ≤ H := List.prod_nonneg fun t ht => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    exact zero_le_one.trans (one_le_componentAbundancy _ _)
  have lpos : 0 ≤ lower.value := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have upos : 0 ≤ upper.value := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hl' : lower.value*(componentAbundancy a (u.factorization a)*H) < 1 := by
    rw [lower_value]
    dsimp [H]
    linarith only [hb.1]
  have hu' : 1 < upper.value*(componentAbundancy a (u.factorization a)*H) := by
    rw [upper_value]
    dsimp [H]
    linarith only [hb.2]
  suffices hbad : false = true by contradiction
  apply hcert
  · rw [mul_value,mul_assoc]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right zlo pos) lpos) hl'
  · rw [mul_value,mul_assoc]
    exact lt_of_lt_of_le hu'
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right zhi pos) upos)

/-- The full search starts immediately after the least free base. -/
theorem front_excluded {u P a : ℕ} {xs trials : List ℕ} {scale : ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P ∈ u.primeFactors) (hbig : 10^31 < P)
    (hxs : freeBases u P = a :: xs) (hlen : xs.length=4) (ha : a≤131)
    (ht : ∀ q ∈ trials, q.Prime ∧ q ≠ 13 ∧ q ≠ 61 ∧ (q<a ∨ q%3=1))
    (hcheck : frontCheck trials scale a) : False := by
  have hp := freeBases_sorted u P
  rw [hxs,List.pairwise_cons] at hp
  exact front_excluded_after hu hsq h hs hP hbig hxs hlen ha ht hp.1 hcheck

end OddPerfect.FiveThirds.EightTerminal
