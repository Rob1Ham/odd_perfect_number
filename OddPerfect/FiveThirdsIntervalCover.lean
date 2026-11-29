module

public import OddPerfect.SpoofBoxes
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Partial abundancy at a large residual prime

BRANCH_MAP: A1.
Closure: When the largest residual prime exceeds seven trillion, exclude all
small sorted supports whose component intervals miss the residual abundancy.
-/

public section

namespace OddPerfect.FiveThirds
open SpoofBox

namespace IntervalCheck

@[expose] def mulR (a b : Ratio) : Ratio := ⟨a.num*b.num, a.den*b.den⟩
@[expose] def powR (a : Ratio) (n : ℕ) : Ratio := ⟨a.num^n, a.den^n⟩
@[expose] def above (a : Ratio) : Bool := a.den ≤ a.num
@[expose] def below (a : Ratio) : Bool := a.num ≤ a.den

@[expose] def up (p : ℕ) := Ratio.limit p
@[expose] def finite (p e : ℕ) := Ratio.geometric p e
@[expose] def normalizer : Ratio := ⟨2815321,2950753⟩
@[expose] def lowerStart : Ratio := mulR (mulR normalizer (finite 131 10)) (finite 21491 28)
@[expose] def upperStart : Ratio := mulR (mulR (mulR normalizer (up 131)) (up 21491)) (up 7000000000000)
@[expose] def exception : List ℕ := [29,251,5231,5792789]

@[expose] def choices (ban83 : Bool) (p : ℕ) : List (Ratio × Ratio) :=
  if p ≤ 500 then
    let tail := [(finite p 6, finite p 6), (finite p 10, up p)]
    if p%5 = 1 ∨ (ban83 = true ∧ p=83) then tail else (finite p 4, finite p 4) :: tail
  else [(finite p 4,up p)]

@[expose] def wheel : ℕ := 165002724387657671671525418264215

@[expose] def primePass (p : ℕ) : Bool :=
  if p ≤ 223 then decide p.Prime else p.gcd wheel == 1

private theorem prime_pass {p : ℕ} (hp : p.Prime) : primePass p = true := by
  unfold primePass
  split
  · simp [hp]
  · rename_i h
    apply beq_iff_eq.mpr
    change p.Coprime wheel
    let ds : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 109, 223]
    rw [show wheel = ds.prod by decide]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro d hd
    have hd' : 0 < d ∧ d ≤ 223 := by
      have H : ∀ n ∈ ds, 0 < n ∧ n ≤ 223 := by decide
      exact H d hd
    exact hp.coprime_iff_not_dvd.mpr (fun hdiv => h (le_trans (Nat.le_of_dvd hd'.1 hdiv) hd'.2))

@[expose] def candidates (floor cap : ℕ) : List ℕ :=
  let a := (floor+1)/6
  ((List.range (cap/6+1-a)).map (fun i => 6*(a+i)+5)).filter
    (fun p => floor < p && p ≤ cap && p != 131 && p != 21491 && primePass p)

end IntervalCheck

open IntervalCheck

/-- Recursion by the number of remaining prime bases. A failed upper cutoff
returns false. Every proposed finite cutoff is verified at its boundary. -/
@[expose] def partialIndexCheck (pick : ℕ → List (Ratio × Ratio)) (keep : List ℕ → Bool) : ℕ → ℕ → Ratio → Ratio → List ℕ → Bool
  | 0, _, lo, hi, revBases => above lo || below hi || keep revBases.reverse
  | k+1, last, lo, hi, revBases =>
    if above lo then true else if above hi then false else
    let low := lo.num / (lo.den-lo.num)
    let cap := max 2 ((k+1)*hi.den / (hi.den-hi.num))
    (low ≤ last || above (mulR lo (finite low 1))) &&
      below (mulR hi (powR (up (cap+1)) (k+1))) &&
      (candidates (max low last) cap).all (fun p =>
        (pick p).all (fun z => partialIndexCheck pick keep k p (mulR lo z.1) (mulR hi z.2) (p::revBases)))

abbrev IntervalCheck.admissible (e : ℕ → ℕ) (p : ℕ) : Prop :=
  29 ≤ p ∧ p.Prime ∧ p%6 = 5 ∧ p ≠ 131 ∧ p ≠ 21491 ∧ 4 ≤ e p ∧
    (e p%6 = 0 ∨ e p%6 = 4) ∧ ¬(p%5 = 1 ∧ 5 ∣ e p + 1)

private abbrev prodH (e : ℕ → ℕ) (xs : List ℕ) :=
  (xs.map (fun p => componentAbundancy p (e p))).prod

private theorem mulR_value (a b : Ratio) : (mulR a b).value = a.value * b.value := by
  simp only [mulR, Ratio.value, Nat.cast_mul, div_mul_div_comm]

private theorem powR_value (a : Ratio) (k : ℕ) : (powR a k).value = a.value ^ k := by
  simp only [powR, Ratio.value, Nat.cast_pow, div_pow]

private theorem above_value {a : Ratio} (ha : 0 < a.den) (h : above a) : 1 ≤ a.value := by
  exact (le_div_iff₀ (by exact_mod_cast ha)).mpr (by simpa using
    (show (a.den:ℚ) ≤ a.num by exact_mod_cast (of_decide_eq_true h : a.den ≤ a.num)))

private theorem below_value {a : Ratio} (ha : 0 < a.den) (h : below a) : a.value ≤ 1 := by
  exact (div_le_iff₀ (by exact_mod_cast ha)).mpr (by simpa using
    (show (a.num:ℚ) ≤ a.den by exact_mod_cast (of_decide_eq_true h : a.num ≤ a.den)))

private theorem ratio_nonneg (a : Ratio) : 0 ≤ a.value := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem geo_den {p : ℕ} (hp : 1 < p) (e : ℕ) : 0 < (finite p e).den :=
  Nat.mul_pos (Nat.sub_pos_of_lt hp) (pow_pos (by omega) _)

private theorem upper_le {b p : ℕ} (hb : 1 < b) (hbp : b ≤ p) (e : ℕ) :
    componentAbundancy p e ≤ (up b).value := by
  have hp : 1 < p := hb.trans_le hbp
  apply le_trans _ (primeAbundancyLimit_antitone hb hbp)
  simpa [primeAbundancyLimit, Nat.cast_sub hp.le] using (componentAbundancy_lt_limit hp e).le

private theorem prod_lower (e : ℕ → ℕ) (xs : List ℕ) : 1 ≤ prodH e xs := by
  induction xs with
  | nil => simp [prodH]
  | cons p ps ih =>
    exact one_mul (1:ℚ) ▸ mul_le_mul (one_le_componentAbundancy p _) ih (by decide)
      (zero_le_one.trans (one_le_componentAbundancy p _))

private theorem prod_upper {e : ℕ → ℕ} {b : ℕ} (hb : 1 < b) {xs : List ℕ}
    (hs : ∀ p ∈ xs, b ≤ p) : prodH e xs ≤ (up b).value ^ xs.length := by
  induction xs with
  | nil => simp [prodH]
  | cons p ps ih =>
    have h := mul_le_mul (upper_le hb (hs p (by simp)) (e p))
      (ih fun q hq => hs q (by simp [hq])) (zero_le_one.trans (prod_lower _ _)) (ratio_nonneg _)
    simpa only [prodH, List.map_cons, List.prod_cons, List.length_cons, pow_succ'] using h

private theorem candidates_mem {p u v : ℕ} (had : p.Prime) (h6 : p%6=5)
    (h131 : p ≠ 131) (hr : p ≠ 21491) (hlo : u < p) (hhi : p ≤ v) : p ∈ candidates u v := by
  unfold candidates
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨p/6-(u+1)/6,List.mem_range.mpr (by omega),by omega⟩, ?_⟩
  simp [hlo,hhi,h131,hr,prime_pass had]

theorem choices_cover {ban83 : Bool} {e : ℕ → ℕ} {p : ℕ} (hh : admissible e p) (h83 : ban83 = true → p = 83 → e p ≠ 4) :
    ∃ z ∈ choices ban83 p, 0 < z.1.den ∧ 0 < z.2.den ∧
      z.1.value ≤ componentAbundancy p (e p) ∧ componentAbundancy p (e p) ≤ z.2.value := by
  obtain ⟨h29,_,_,_,_,he,hmod,h5⟩ := hh
  have hp : 1 < p := by omega
  have exact_choice (a : ℕ) (ha : e p = a)
      (hm : (finite p a, finite p a) ∈ choices ban83 p) :
      ∃ z ∈ choices ban83 p, 0 < z.1.den ∧ 0 < z.2.den ∧ z.1.value ≤ componentAbundancy p (e p)
        ∧ componentAbundancy p (e p) ≤ z.2.value := by
    refine ⟨_,hm, geo_den hp _,geo_den hp _,?_,?_⟩ <;> rw [ha,finite,geometric_value hp]
  have tail (a : ℕ) (ha : a ≤ e p) (hm : (finite p a, up p) ∈ choices ban83 p) :
      ∃ z ∈ choices ban83 p, 0 < z.1.den ∧ 0 < z.2.den ∧ z.1.value ≤ componentAbundancy p (e p)
        ∧ componentAbundancy p (e p) ≤ z.2.value := by
    refine ⟨_,hm,geo_den hp _,Nat.sub_pos_of_lt hp,?_,upper_le hp le_rfl _⟩
    rw [finite,geometric_value hp]
    exact (componentAbundancy_strictMono (by omega)).monotone ha
  by_cases hm : p ≤ 500
  · by_cases h4 : e p = 4
    · have h5' : p%5 ≠ 1 := fun hp5 => h5 ⟨hp5,by simp [h4]⟩
      exact exact_choice 4 h4 (by have hv : ¬(ban83=true ∧ p=83) := fun hh => h83 hh.1 hh.2 h4; simp [choices,hm,h5',hv])
    by_cases h6 : e p = 6
    · exact exact_choice 6 h6 (by by_cases h : p%5=1 ∨ (ban83=true ∧ p=83) <;> simp [choices,hm,h])
    exact tail 10 (by omega) (by by_cases h : p%5=1 ∨ (ban83=true ∧ p=83) <;> simp [choices,hm,h])
  · exact tail 4 he (by simp [choices,hm])

private theorem impossible_low {lo : Ratio} {e : ℕ → ℕ} {xs : List ℕ} (hlo : 0 < lo.den)
    (hl : lo.value * prodH e xs < 1) (h : above lo) : False :=
  hl.not_ge (one_mul (1:ℚ) ▸ mul_le_mul (above_value hlo h) (prod_lower e xs) (by decide) (ratio_nonneg _))

/-- A successful enumeration covers all sorted lists realizing the partial product
with the supplied factor bounds. The caller chooses the allowed terminal lists. -/
theorem partial_index_certificate {pick : ℕ → List (Ratio × Ratio)} {keep : List ℕ → Bool} {e : ℕ → ℕ} {k : ℕ} {last : ℕ} {lo hi : Ratio} {revBases xs : List ℕ}
    (hc : partialIndexCheck pick keep k last lo hi revBases) (hlen : xs.length = k) (hsort : xs.Pairwise (· < ·))
    (hbase : ∀ p ∈ xs, last < p) (hall : ∀ p ∈ xs, 29 ≤ p ∧ p.Prime ∧ p%6 = 5 ∧ p ≠ 131 ∧ p ≠ 21491 ∧ 1 ≤ e p)
    (hcover : ∀ p ∈ xs, ∃ z ∈ pick p, 0 < z.1.den ∧ 0 < z.2.den ∧
      z.1.value ≤ componentAbundancy p (e p) ∧ componentAbundancy p (e p) ≤ z.2.value)
    (hlo : 0 < lo.den) (hhi : 0 < hi.den)
    (hl : lo.value * (xs.map (fun p => componentAbundancy p (e p))).prod < 1) (hh : 1 < hi.value * (xs.map (fun p => componentAbundancy p (e p))).prod) :
    keep (revBases.reverse ++ xs) = true := by
  induction xs generalizing k last lo hi revBases with
  | nil =>
    cases k with
    | succ k => simp at hlen
    | zero =>
      simp only [partialIndexCheck,Bool.or_eq_true] at hc
      rcases hc with (ha|hb)|he
      · exact (impossible_low hlo hl ha).elim
      · simp only [List.map_nil,List.prod_nil,mul_one] at hh
        exact (hh.not_ge (below_value hhi hb)).elim
      · simpa using he
  | cons p ps ih =>
    obtain ⟨hord,htail⟩ := List.pairwise_cons.mp hsort
    have had := hall p (by simp)
    have hp : 1 < p := by have := had.1; omega
    have hlast := hbase p (by simp)
    subst k
    simp only [List.length_cons,partialIndexCheck] at hc
    by_cases hat : above lo
    · exact (impossible_low hlo hl hat).elim
    by_cases hbt : above hi
    · simp [hat,hbt] at hc
    simp only [hat, hbt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at hc
    let low := lo.num / (lo.den-lo.num)
    let cap := max 2 ((ps.length+1)*hi.den/(hi.den-hi.num))
    have hlow : low < p := by
      rcases hc.1.1 with hcut | hcut
      · exact hcut.trans_lt hlast
      by_contra! hb
      have hb' : 1 < low := hp.trans_le hb
      have hv := above_value (a := mulR lo (finite low 1))
        (Nat.mul_pos hlo (geo_den hb' 1)) hcut
      rw [mulR_value,finite,geometric_value hb'] at hv
      have hh1 := (componentAbundancy_antitone hp.le hb 1).trans
        ((componentAbundancy_strictMono hp.le).monotone (show 1 ≤ e p from had.2.2.2.2.2))
      have hge := le_mul_of_one_le_right (zero_le_one.trans (one_le_componentAbundancy p (e p)))
        (prod_lower e ps)
      exact hl.not_ge (hv.trans (mul_le_mul_of_nonneg_left (hh1.trans hge) (ratio_nonneg lo)))
    have hcap : p ≤ cap := by
      by_contra! hb
      have hc2 : 1 < cap+1 := by dsimp [cap]; omega
      have hv := below_value (a := mulR hi (powR (up (cap+1)) (ps.length+1)))
        (Nat.mul_pos hhi (pow_pos (Nat.sub_pos_of_lt hc2) _)) hc.1.2
      rw [mulR_value,powR_value] at hv
      have hmin : ∀ q ∈ p::ps, cap+1 ≤ q := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl|ht
        · omega
        · have := hord q ht; omega
      exact hh.not_ge ((mul_le_mul_of_nonneg_left (prod_upper (e := e) hc2 hmin)
        (ratio_nonneg hi)).trans hv)
    have hpm := candidates_mem had.2.1 had.2.2.1 had.2.2.2.1 had.2.2.2.2.1
      (max_lt hlow hlast) hcap
    obtain ⟨z,hz,hzl,hzu,hza,hzb⟩ := hcover p (by simp)
    have hnext := List.all_eq_true.mp (List.all_eq_true.mp hc.2 p hpm) z hz
    have hrec := ih (last := p) (lo := mulR lo z.1) (hi := mulR hi z.2) (revBases := p::revBases)
      hnext rfl htail hord (fun q hq => hall q (by simp [hq]))
      (fun q hq => hcover q (by simp [hq])) (Nat.mul_pos hlo hzl) (Nat.mul_pos hhi hzu)
    apply (by simpa [List.reverse_cons, List.append_assoc] using hrec : _)
    · rw [mulR_value,mul_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hza
        (zero_le_one.trans (prod_lower e ps))) (ratio_nonneg lo)) hl
    · rw [mulR_value,mul_assoc]
      exact lt_of_lt_of_le hh (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzb
        (zero_le_one.trans (prod_lower e ps))) (ratio_nonneg hi))

private theorem upperStart_value :
    upperStart.value = normalizer.value * primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
        primeAbundancyLimit 7000000000000 := by
  unfold upperStart
  simp only [mulR_value]
  rfl

private theorem lowerStart_value :
    lowerStart.value = normalizer.value * componentAbundancy 131 10 * componentAbundancy 21491 28 := by
  unfold lowerStart
  rw [mulR_value,mulR_value,finite,finite,geometric_value (by decide),geometric_value (by decide)]

@[expose] def IntervalCheck.smallCheck (ban83 : Bool) := partialIndexCheck (choices ban83) (fun xs => xs == exception)

private theorem normalized_cover {ban83 : Bool} {start : ℕ} {xs : List ℕ} (e : ℕ → ℕ) (hsort : xs.Pairwise (· < ·))
    (hall : ∀ p ∈ xs, admissible e p)
    (hlo : componentAbundancy 131 10 * componentAbundancy 21491 28 * prodH e xs < (2950753/2815321:ℚ))
    (hhi : (2950753/2815321:ℚ) < primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit 7000000000000 * prodH e xs)
    (hm : ∀ p ∈ xs, start < p) (h83 : ∀ p ∈ xs, ban83=true → p=83 → e p≠4)
    (hcheck : smallCheck ban83 xs.length start lowerStart upperStart []) : xs = exception := by
  have ha : ∀ p ∈ xs, 29 ≤ p ∧ p.Prime ∧ p%6 = 5 ∧ p ≠ 131 ∧ p ≠ 21491 ∧ 1 ≤ e p := by
    intro p hp
    obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := hall p hp
    exact ⟨h1,h2,h3,h4,h5,by omega⟩
  have hc := partial_index_certificate hcheck rfl hsort hm ha
    (fun p hp => choices_cover (hall p hp) (h83 p hp)) (by decide) (by decide)
  rw [lowerStart_value,upperStart_value] at hc
  have hn : normalizer.value = (2815321/2950753:ℚ) := by norm_num [normalizer, Ratio.value]
  rw [hn] at hc
  apply beq_iff_eq.mp
  apply hc
  · linarith only [hlo]
  · linarith only [hhi]

/-- The closed arithmetic check at the residual fixed factors. -/
@[expose] def smallSupportCheck (ban83 : Bool) (k start : ℕ) :=
  smallCheck ban83 k start lowerStart upperStart []

/-- A checked residual interval restricts the list of the remaining bases. -/
theorem large_prime_interval_of_check {ban83 : Bool} {start : ℕ} {xs : List ℕ} (e : ℕ → ℕ) (hsort : xs.Pairwise (· < ·))
    (hall : ∀ p ∈ xs, 29 ≤ p ∧ p.Prime ∧ p%6 = 5 ∧ p ≠ 131 ∧ p ≠ 21491 ∧ 4 ≤ e p ∧
      (e p%6 = 0 ∨ e p%6 = 4) ∧ ¬(p%5 = 1 ∧ 5 ∣ e p + 1))
    (hlo : componentAbundancy 131 10 * componentAbundancy 21491 28 *
      (xs.map (fun p => componentAbundancy p (e p))).prod < (2950753/2815321:ℚ))
    (hhi : (2950753/2815321:ℚ) < primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit 7000000000000 * (xs.map (fun p => componentAbundancy p (e p))).prod)
    (hm : ∀ p ∈ xs, start < p) (h83 : ∀ p ∈ xs, ban83 = true → p = 83 → e p ≠ 4)
    (hc : smallSupportCheck ban83 xs.length start) : xs = [29,251,5231,5792789] :=
  normalized_cover e hsort hall hlo hhi hm h83 hc

end OddPerfect.FiveThirds
