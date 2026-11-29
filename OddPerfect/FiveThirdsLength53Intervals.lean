module

public import OddPerfect.SpoofBoxes

/-!
# At most three free prime bases on the length-53 branch

BRANCH_MAP: A1.
Closure: Exclude the at-most-eleven-prime subcase once two bases above one
billion and the fixed bases 61, 107 and 2333 have been reserved.
-/

public section
namespace OddPerfect.FiveThirds
namespace Length53Intervals

private abbrev T : ℚ := 65 / 61
private abbrev H := primeAbundancyLimit
private abbrev I := componentAbundancy
private abbrev L := I 61 4 * I 107 4 * I 2333 4
private abbrev U := H 61 * H 107 * H 2333 * H (10^9) * H (10^9)
private abbrev E (a : ℕ) := if a = 29 then 6 else 4
private abbrev prodI (e : ℕ → ℕ) (xs : List ℕ) := (xs.map (fun p => I p (e p))).prod

private theorem upper_base {b p : ℕ} (hb : 1 < b) (h : b ≤ p) (e : ℕ) : I p e ≤ H b := by
  have hp := hb.trans_le h
  exact ((by simpa [primeAbundancyLimit, Nat.cast_sub hp.le] using
    (componentAbundancy_lt_limit hp e).le : I p e ≤ H p)).trans (primeAbundancyLimit_antitone hb h)

private theorem prod_one_le (e : ℕ → ℕ) (xs : List ℕ) : 1 ≤ prodI e xs := by
  induction xs with
  | nil => simp [prodI]
  | cons p ps ih => exact one_le_mul_of_one_le_of_one_le (one_le_componentAbundancy ..) ih

private theorem prod_cap {e : ℕ → ℕ} {xs : List ℕ} {b k : ℕ} (hb : 1 < b)
    (hs : ∀ x ∈ xs, b ≤ x) (hk : xs.length ≤ k) : prodI e xs ≤ H b ^ k := by
  have cap : prodI e xs ≤ H b ^ xs.length := by
    clear hk
    induction xs with
    | nil => simp [prodI]
    | cons p ps ih =>
      simp only [List.length_cons, pow_succ']
      apply mul_le_mul (upper_base hb (hs p (by simp)) _)
        (ih (fun q hq => hs q (by simp [hq]))) (zero_le_one.trans (prod_one_le e ps))
      exact zero_le_one.trans ((one_le_componentAbundancy p (e p)).trans (upper_base hb (hs p (by simp)) (e p)))
  exact cap.trans (pow_le_pow_right₀ ((one_le_componentAbundancy b 0).trans (upper_base hb le_rfl _)) hk)

/-- The last candidate at or below the crossing, rounded down to 5 modulo 6.
Both endpoints will be checked, including when the crossing is integral. -/
private def lastBefore (hi : ℚ) : ℕ :=
  let r := T / (T - hi)
  let v := r.num.toNat / r.den
  6 * ((v - 5) / 6) + 5

private def lastCheck (prev : ℕ) (lo hi : ℚ) : Bool :=
  decide (T < lo) || decide (hi * H prev < T) ||
    let n := lastBefore hi
    (decide (n ≤ prev) || decide (T < lo * I n 4)) && decide (hi * H (n+6) < T)

private theorem last_sound {x prev e : ℕ} {lo hi : ℚ} (hp : 1 < prev) (hlt : prev < x)
    (hx : x % 6 = 5) (he : 4 ≤ e) (hl0 : 0 ≤ lo) (hu0 : 0 ≤ hi)
    (hc : lastCheck prev lo hi = true) (hlo : lo * I x e ≤ T) (hhi : T ≤ hi * I x e) : False := by
  simp only [lastCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with (h|h)|⟨hl,hu⟩
  · exact h.not_ge ((le_mul_of_one_le_right hl0 (one_le_componentAbundancy x e)).trans hlo)
  · exact h.not_ge (hhi.trans (mul_le_mul_of_nonneg_left (upper_base hp hlt.le _) hu0))
  · let n := lastBefore hi
    have hn : n % 6 = 5 := by simp [n,lastBefore]
    by_cases hxn : x ≤ n
    · rcases hl with hl|hl
      · omega
      · have low := (componentAbundancy_antitone (by omega : 0 < x) hxn 4).trans
          ((componentAbundancy_strictMono (by omega : 0 < x)).monotone he)
        exact hl.not_ge ((mul_le_mul_of_nonneg_left low hl0).trans hlo)
    · have hnx : n+6 ≤ x := by omega
      exact hu.not_ge (hhi.trans (mul_le_mul_of_nonneg_left (upper_base (by omega) hnx _) hu0))

private def eligible (lo hi : ℕ) : List ℕ :=
  ((List.range (hi / 6 + 1)).map (fun j => 6*j+5)).filter
    (fun p => lo ≤ p && p < hi && p % 5 != 0)

private theorem mem_eligible {p lo hi : ℕ} (hl : lo ≤ p) (hu : p < hi)
    (hr : p % 6 = 5) (h5 : p % 5 ≠ 0) : p ∈ eligible lo hi := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨p/6, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
  simp [hl,hu,h5]

private def row (a : ℕ) : Bool :=
  let lo := L * I a (E a)
  let hi := U * H a
  lastCheck a lo hi && (eligible (a+1) 1000).all (fun b =>
    lastCheck b (lo * I b 4) (hi * H b))

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 80000 in
private theorem checked : (eligible 29 83).all row = true := by decide +kernel

private theorem prefix_bounds {p e m : ℕ} {lo hi r : ℚ} (hp : 1 < p) (he : m ≤ e)
    (hl : 0 ≤ lo) (hu : 0 ≤ hi) (hr : 0 ≤ r)
    (hlo : lo * (I p e * r) ≤ T) (hhi : T ≤ hi * (I p e * r)) :
    lo * I p m * r ≤ T ∧ T ≤ hi * H p * r := by
  rw [← mul_assoc] at hlo hhi
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((componentAbundancy_strictMono hp.le).monotone he) hl) hr).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (upper_base hp le_rfl _) hu) hr)⟩

end Length53Intervals
open Length53Intervals

/-- Three free bases cannot reach the residual index in the closed product
interval. Exponent six at 29 suffices. Composite bases satisfying the same
residues are allowed, and the last base has no assumed upper bound. -/
theorem length_fifty_three_intervals {xs : List ℕ} (e : ℕ → ℕ)
    (hsort : xs.Pairwise (· < ·))
    (hgood : ∀ p ∈ xs, p % 6 = 5 ∧ p % 5 ≠ 0 ∧ 4 ≤ e p ∧ (p = 29 → 6 ≤ e p))
    (hlen : xs.length ≤ 3)
    (hlo : componentAbundancy 61 4 * componentAbundancy 107 4 * componentAbundancy 2333 4 *
      (xs.map (fun p => componentAbundancy p (e p))).prod ≤ (65/61:ℚ))
    (hhi : (65/61:ℚ) ≤ primeAbundancyLimit 61 * primeAbundancyLimit 107 *
      primeAbundancyLimit 2333 * primeAbundancyLimit (10^9) * primeAbundancyLimit (10^9) *
      (xs.map (fun p => componentAbundancy p (e p))).prod) : False := by
  change L * prodI e xs ≤ T at hlo
  change T ≤ U * prodI e xs at hhi
  have hL : 0 ≤ L := by decide +kernel
  have hU : 0 ≤ U := by decide +kernel
  cases xs with
  | nil =>
    change T ≤ U * 1 at hhi
    exact (by decide +kernel : U * 1 < T).not_ge hhi
  | cons a bs =>
    obtain ⟨ha6, ha5, hae, ha29⟩ := hgood a (by simp)
    obtain ⟨habs,hsbs⟩ := List.pairwise_cons.mp hsort
    have hmin (x) (hx : x ∈ a::bs) : a ≤ x := by
      rcases List.mem_cons.mp hx with rfl|h
      · rfl
      · exact (habs x h).le
    have ha : 29 ≤ a := by
      by_contra! h
      have h23 : a ≤ 23 := by omega
      have hbase := (componentAbundancy_antitone (by omega : 0<a) h23 4).trans
        ((componentAbundancy_strictMono (by omega : 0<a)).monotone hae)
      have htail := le_mul_of_one_le_right (zero_le_one.trans (one_le_componentAbundancy a (e a)))
        (prod_one_le e bs)
      exact (by decide +kernel : T < L * I 23 4).not_ge
        ((mul_le_mul_of_nonneg_left (hbase.trans htail) hL).trans hlo)
    have ha83 : a < 83 := by
      by_contra! h
      exact (by decide +kernel : U * H 83 ^ 3 < T).not_ge
        (hhi.trans (mul_le_mul_of_nonneg_left
          (prod_cap (by decide) (fun x hx => h.trans (hmin x hx)) hlen) hU))
    have hrow := List.all_eq_true.mp checked a (mem_eligible ha ha83 ha6 ha5)
    obtain ⟨hrowA,hrowB⟩ := (by simpa only [row,Bool.and_eq_true] using hrow :
      lastCheck a (L * I a (E a)) (U * H a) = true ∧ _)
    have hEa : E a ≤ e a := by
      by_cases h : a = 29
      · simpa [E,h] using ha29 h
      · simpa [E,h] using hae
    have hIa : 0 ≤ L * I a (E a) := mul_nonneg hL (zero_le_one.trans (one_le_componentAbundancy ..))
    have hHa : 0 ≤ U * H a := mul_nonneg hU (zero_le_one.trans
      ((one_le_componentAbundancy a 4).trans (upper_base (by omega) le_rfl _)))
    obtain ⟨loA,hiA⟩ := prefix_bounds (by omega : 1<a) hEa hL hU
      (zero_le_one.trans (prod_one_le e bs)) hlo hhi
    cases bs with
    | nil =>
      have hbound := primeAbundancyLimit_antitone (by decide : 1<29) ha
      simp only [prodI,List.map_nil,List.prod_nil,mul_one] at hiA
      exact (by decide +kernel : U * H 29 < T).not_ge (hiA.trans (mul_le_mul_of_nonneg_left hbound hU))
    | cons b cs =>
      have ab := habs b List.mem_cons_self
      obtain ⟨hb6,hb5,hbe,_⟩ := hgood b (by simp)
      obtain ⟨hbcs,_⟩ := List.pairwise_cons.mp hsbs
      have hb1000 : b < 1000 := by
        by_contra! h
        have tail : ∀ x ∈ b::cs, 1000 ≤ x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact h
          · exact h.trans (hbcs x hx).le
        have cap := prod_cap (e:=e) (by decide : 1<1000) tail
          (show (b::cs).length ≤ 2 by simp only [List.length_cons] at hlen ⊢; omega)
        have head := primeAbundancyLimit_antitone (by decide : 1<29) ha
        exact (by decide +kernel : U * H 29 * H 1000 ^ 2 < T).not_ge
          (hiA.trans (mul_le_mul (mul_le_mul_of_nonneg_left head hU) cap
            (zero_le_one.trans (prod_one_le e _)) (by decide +kernel)))
      cases cs with
      | nil =>
        simp only [prodI,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at loA hiA
        exact last_sound (by omega) ab hb6 hbe hIa hHa hrowA loA hiA
      | cons c ds =>
        have bc := hbcs c List.mem_cons_self
        obtain ⟨hc6,_,hce,_⟩ := hgood c (by simp)
        have hc := List.all_eq_true.mp hrowB b (mem_eligible (by omega) hb1000 hb6 hb5)
        have hempty : ds = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at hlen
          omega
        subst ds
        obtain ⟨loB,hiB⟩ := prefix_bounds (by omega : 1<b) hbe hIa hHa
          (zero_le_one.trans (one_le_componentAbundancy c (e c)))
          (by simpa only [prodI,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using loA)
          (by simpa only [prodI,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using hiA)
        exact last_sound (by omega) bc hc6 hce
          (mul_nonneg hIa (zero_le_one.trans (one_le_componentAbundancy ..)))
          (mul_nonneg hHa (zero_le_one.trans ((one_le_componentAbundancy b 4).trans
            (upper_base (by omega) le_rfl _)))) hc loB hiB

end OddPerfect.FiveThirds
