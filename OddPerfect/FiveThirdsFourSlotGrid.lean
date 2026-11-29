module

public import OddPerfect.SpoofBoxes
import Mathlib.Algebra.Order.Floor.Div

/-!
# Outward rounding for four remaining prime powers

BRANCH_MAP: A1.
Closure: Exclude every cofactor with three primes above 10^17 and at most
eight prime divisors by covering all admissible exponents of its four
remaining components. The last interval for each base extends to the limiting
abundancy, so the exponent and the size of the component need no upper bound.
-/

public section
namespace OddPerfect.FiveThirds.FourSlotGrid

abbrev D : ℕ := 10^24
abbrev K : ℕ := 10^17

@[expose] def val (n : ℕ) : ℚ := (n : ℚ) / (D : ℚ)
@[expose] def up (a b : ℕ) : ℕ := (a+b-1)/b

@[expose] def lowH (p e : ℕ) : ℕ := D * (p^(e+1)-1) / ((p-1)*p^e)
@[expose] def hiH (p e : ℕ) : ℕ := up (D * (p^(e+1)-1)) ((p-1)*p^e)
@[expose] def lim (p : ℕ) : ℕ := up (D*p) (p-1)
@[expose] def times (a b : ℕ) : ℕ := a*b/D
@[expose] def hiTimes (a b : ℕ) : ℕ := up (a*b) D

private theorem scale_pos : (0:ℚ) < D := by norm_num [D]

theorem val_nonneg (n : ℕ) : 0 ≤ val n := div_nonneg (Nat.cast_nonneg _) scale_pos.le

/-- Rounding a quotient up gives the least integer with the required product. -/
theorem up_le_iff {a b c : ℕ} (hb : 0 < b) : up a b ≤ c ↔ a ≤ b*c :=
  ceilDiv_le_iff_le_mul hb

theorem le_up_mul (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ up a b*b :=
  ((up_le_iff hb).mp (le_refl (up a b))).trans_eq (Nat.mul_comm _ _)

private theorem floor_ratio (a : ℕ) {b : ℕ} (hb : 0 < b) :
    val (D*a/b) ≤ (a:ℚ)/b := by
  apply (div_le_div_iff₀ scale_pos (by exact_mod_cast hb)).mpr
  have step : D*a/b*b ≤ a*D := (Nat.div_mul_le_self _ _).trans_eq (Nat.mul_comm _ _)
  exact_mod_cast step

private theorem ceil_ratio (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℚ)/b ≤ val (up (D*a) b) := by
  apply (div_le_div_iff₀ (by exact_mod_cast hb) scale_pos).mpr
  have step : a*D ≤ up (D*a) b*b := (Nat.mul_comm a D).le.trans (le_up_mul _ hb)
  exact_mod_cast step

theorem lowH_le {p : ℕ} (hp : 1 < p) (e : ℕ) : val (lowH p e) ≤ componentAbundancy p e := by
  rw [← SpoofBox.geometric_value hp e]
  exact floor_ratio _ (Nat.mul_pos (Nat.sub_pos_of_lt hp) (pow_pos (by omega) _))

theorem le_hiH {p : ℕ} (hp : 1 < p) (e : ℕ) : componentAbundancy p e ≤ val (hiH p e) := by
  rw [← SpoofBox.geometric_value hp e]
  exact ceil_ratio _ (Nat.mul_pos (Nat.sub_pos_of_lt hp) (pow_pos (by omega) _))

theorem limit_le_lim {p : ℕ} (hp : 1 < p) : primeAbundancyLimit p ≤ val (lim p) :=
  ceil_ratio _ (Nat.sub_pos_of_lt hp)

theorem le_lim {p : ℕ} (hp : 1 < p) (e : ℕ) : componentAbundancy p e ≤ val (lim p) :=
  (by simpa only [primeAbundancyLimit, Nat.cast_sub hp.le, Nat.cast_one] using
    (componentAbundancy_lt_limit hp e).le : componentAbundancy p e ≤ primeAbundancyLimit p).trans
    (limit_le_lim hp)

theorem times_le (a b : ℕ) : val (times a b) ≤ val a * val b := by
  have step : ((times a b : ℕ) : ℚ) ≤ (a:ℚ)*b/D := (le_div_iff₀ scale_pos).mpr (by
    exact_mod_cast Nat.div_mul_le_self (a*b) D)
  exact (div_le_div_of_nonneg_right step scale_pos.le).trans_eq (by unfold val; ring)

theorem le_hiTimes (a b : ℕ) : val a * val b ≤ val (hiTimes a b) := by
  have step : (a:ℚ)*b/D ≤ ((hiTimes a b : ℕ) : ℚ) := (div_le_iff₀ scale_pos).mpr (by
    exact_mod_cast le_up_mul (a*b) (by decide : 0 < D))
  exact (by unfold val; ring : val a * val b = ((a:ℚ)*b/D)/D).le.trans
    (div_le_div_of_nonneg_right step scale_pos.le)

/-- Enclose the listed exponents individually, followed by a single interval
from the last exponent all the way to the geometric limit. -/
@[expose] def exponentBounds (p : ℕ) (es : List ℕ) (last : ℕ) : List (ℕ × ℕ) :=
  (es.map (fun e => (lowH p e, hiH p e))) ++ [(lowH p last, lim p)]

/-- Ten bases require narrower exponent intervals in the four-slot check.
Every other base uses the single interval from exponent four onward. -/
@[expose] def bounds (p : ℕ) : List (ℕ × ℕ) :=
  if 521 < p then exponentBounds p [] 4
  else if p = 23 then exponentBounds p [4,6,10] 12
  else if p = 41 then exponentBounds p [4,6] 10
  else if [29,47,53,89,401,419,443,521].contains p then exponentBounds p [4] 6
  else exponentBounds p [] 4

private theorem exponentBounds_cover {p e : ℕ} (hp : 1 < p) (es : List ℕ) (last : ℕ)
    (he : e ∈ es ∨ last ≤ e) : ∃ z ∈ exponentBounds p es last,
      val z.1 ≤ componentAbundancy p e ∧ componentAbundancy p e ≤ val z.2 := by
  rcases he with exactExp|tail
  · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨e,exactExp,rfl⟩),
      lowH_le hp e, le_hiH hp e⟩
  · refine ⟨_,List.mem_append_right _ List.mem_cons_self,?_,le_lim hp e⟩
    exact (lowH_le hp last).trans
      ((componentAbundancy_strictMono (by omega : 0 < p)).monotone tail)

/-- Each actual admissible exponent is covered irrespective of its size. -/
theorem bounds_cover {p e : ℕ} (hp : 1 < p) (he : 4 ≤ e) (hr : e%6=0 ∨ e%6=4) :
    ∃ z ∈ bounds p, val z.1 ≤ componentAbundancy p e ∧ componentAbundancy p e ≤ val z.2 := by
  unfold bounds
  split
  · exact exponentBounds_cover hp _ _ (.inr he)
  split
  · apply exponentBounds_cover hp
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  split
  · apply exponentBounds_cover hp
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  split
  · apply exponentBounds_cover hp
    simp only [List.mem_singleton]
    omega
  · exact exponentBounds_cover hp _ _ (.inr he)

end OddPerfect.FiveThirds.FourSlotGrid
