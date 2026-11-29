module

public import OddPerfect.FiveThirdsQuarticCompute
import Mathlib.Tactic.IntervalCases

/-!
# Coverage of the cached fixed products

BRANCH_MAP: ROOT (five-thirds).
Closure: Every fixed product permitted by the exponent bounds occurs in the
search tree used in the quartic exclusions. Each small replay checks its own
prefix of the exponents at 61 and 131.
-/

public section

namespace OddPerfect.FiveThirds

private def tableBand (a b : ℕ) : Bool :=
  let cap := prefixQuartic 25000000000
  (List.range 19).all fun c =>
    let z := 61^a*131^b*251^c
    decide (cap<z) || (List.range 13).all fun d =>
      let w := z*5231^d
      decide (cap<w) || (List.range 11).all fun e =>
        let v := w*21491^e
        decide (cap<v) || quarticFixedTable.contains v

private theorem replay0_0 : tableBand 0 0 = true := by decide +kernel
private theorem replay0_1 : tableBand 0 1 = true := by decide +kernel
private theorem replay0_2 : tableBand 0 2 = true := by decide +kernel
private theorem replay0_3 : tableBand 0 3 = true := by decide +kernel
private theorem replay0_4 : tableBand 0 4 = true := by decide +kernel
private theorem replay0_5 : tableBand 0 5 = true := by decide +kernel
private theorem replay0_6 : tableBand 0 6 = true := by decide +kernel
private theorem replay0_7 : tableBand 0 7 = true := by decide +kernel
private theorem replay0_8 : tableBand 0 8 = true := by decide +kernel
private theorem replay0_9 : tableBand 0 9 = true := by decide +kernel
private theorem replay0_10 : tableBand 0 10 = true := by decide +kernel
private theorem replay0_11 : tableBand 0 11 = true := by decide +kernel
private theorem replay0_12 : tableBand 0 12 = true := by decide +kernel
private theorem replay0_13 : tableBand 0 13 = true := by decide +kernel
private theorem replay0_14 : tableBand 0 14 = true := by decide +kernel
private theorem replay0_15 : tableBand 0 15 = true := by decide +kernel
private theorem replay0_16 : tableBand 0 16 = true := by decide +kernel
private theorem replay0_17 : tableBand 0 17 = true := by decide +kernel
private theorem replay0_18 : tableBand 0 18 = true := by decide +kernel
private theorem replay0_19 : tableBand 0 19 = true := by decide +kernel
private theorem replay0_20 : tableBand 0 20 = true := by decide +kernel

private theorem band0 {b : ℕ} (hb : b < 21) : tableBand 0 b = true := by
  interval_cases b
  · exact replay0_0
  · exact replay0_1
  · exact replay0_2
  · exact replay0_3
  · exact replay0_4
  · exact replay0_5
  · exact replay0_6
  · exact replay0_7
  · exact replay0_8
  · exact replay0_9
  · exact replay0_10
  · exact replay0_11
  · exact replay0_12
  · exact replay0_13
  · exact replay0_14
  · exact replay0_15
  · exact replay0_16
  · exact replay0_17
  · exact replay0_18
  · exact replay0_19
  · exact replay0_20

private theorem replay1_0 : tableBand 1 0 = true := by decide +kernel
private theorem replay1_1 : tableBand 1 1 = true := by decide +kernel
private theorem replay1_2 : tableBand 1 2 = true := by decide +kernel
private theorem replay1_3 : tableBand 1 3 = true := by decide +kernel
private theorem replay1_4 : tableBand 1 4 = true := by decide +kernel
private theorem replay1_5 : tableBand 1 5 = true := by decide +kernel
private theorem replay1_6 : tableBand 1 6 = true := by decide +kernel
private theorem replay1_7 : tableBand 1 7 = true := by decide +kernel
private theorem replay1_8 : tableBand 1 8 = true := by decide +kernel
private theorem replay1_9 : tableBand 1 9 = true := by decide +kernel
private theorem replay1_10 : tableBand 1 10 = true := by decide +kernel
private theorem replay1_11 : tableBand 1 11 = true := by decide +kernel
private theorem replay1_12 : tableBand 1 12 = true := by decide +kernel
private theorem replay1_13 : tableBand 1 13 = true := by decide +kernel
private theorem replay1_14 : tableBand 1 14 = true := by decide +kernel
private theorem replay1_15 : tableBand 1 15 = true := by decide +kernel
private theorem replay1_16 : tableBand 1 16 = true := by decide +kernel
private theorem replay1_17 : tableBand 1 17 = true := by decide +kernel
private theorem replay1_18 : tableBand 1 18 = true := by decide +kernel
private theorem replay1_19 : tableBand 1 19 = true := by decide +kernel
private theorem replay1_20 : tableBand 1 20 = true := by decide +kernel

private theorem band1 {b : ℕ} (hb : b < 21) : tableBand 1 b = true := by
  interval_cases b
  · exact replay1_0
  · exact replay1_1
  · exact replay1_2
  · exact replay1_3
  · exact replay1_4
  · exact replay1_5
  · exact replay1_6
  · exact replay1_7
  · exact replay1_8
  · exact replay1_9
  · exact replay1_10
  · exact replay1_11
  · exact replay1_12
  · exact replay1_13
  · exact replay1_14
  · exact replay1_15
  · exact replay1_16
  · exact replay1_17
  · exact replay1_18
  · exact replay1_19
  · exact replay1_20

private theorem replay2_0 : tableBand 2 0 = true := by decide +kernel
private theorem replay2_1 : tableBand 2 1 = true := by decide +kernel
private theorem replay2_2 : tableBand 2 2 = true := by decide +kernel
private theorem replay2_3 : tableBand 2 3 = true := by decide +kernel
private theorem replay2_4 : tableBand 2 4 = true := by decide +kernel
private theorem replay2_5 : tableBand 2 5 = true := by decide +kernel
private theorem replay2_6 : tableBand 2 6 = true := by decide +kernel
private theorem replay2_7 : tableBand 2 7 = true := by decide +kernel
private theorem replay2_8 : tableBand 2 8 = true := by decide +kernel
private theorem replay2_9 : tableBand 2 9 = true := by decide +kernel
private theorem replay2_10 : tableBand 2 10 = true := by decide +kernel
private theorem replay2_11 : tableBand 2 11 = true := by decide +kernel
private theorem replay2_12 : tableBand 2 12 = true := by decide +kernel
private theorem replay2_13 : tableBand 2 13 = true := by decide +kernel
private theorem replay2_14 : tableBand 2 14 = true := by decide +kernel
private theorem replay2_15 : tableBand 2 15 = true := by decide +kernel
private theorem replay2_16 : tableBand 2 16 = true := by decide +kernel
private theorem replay2_17 : tableBand 2 17 = true := by decide +kernel
private theorem replay2_18 : tableBand 2 18 = true := by decide +kernel
private theorem replay2_19 : tableBand 2 19 = true := by decide +kernel
private theorem replay2_20 : tableBand 2 20 = true := by decide +kernel

private theorem band2 {b : ℕ} (hb : b < 21) : tableBand 2 b = true := by
  interval_cases b
  · exact replay2_0
  · exact replay2_1
  · exact replay2_2
  · exact replay2_3
  · exact replay2_4
  · exact replay2_5
  · exact replay2_6
  · exact replay2_7
  · exact replay2_8
  · exact replay2_9
  · exact replay2_10
  · exact replay2_11
  · exact replay2_12
  · exact replay2_13
  · exact replay2_14
  · exact replay2_15
  · exact replay2_16
  · exact replay2_17
  · exact replay2_18
  · exact replay2_19
  · exact replay2_20

private theorem replay3_0 : tableBand 3 0 = true := by decide +kernel
private theorem replay3_1 : tableBand 3 1 = true := by decide +kernel
private theorem replay3_2 : tableBand 3 2 = true := by decide +kernel
private theorem replay3_3 : tableBand 3 3 = true := by decide +kernel
private theorem replay3_4 : tableBand 3 4 = true := by decide +kernel
private theorem replay3_5 : tableBand 3 5 = true := by decide +kernel
private theorem replay3_6 : tableBand 3 6 = true := by decide +kernel
private theorem replay3_7 : tableBand 3 7 = true := by decide +kernel
private theorem replay3_8 : tableBand 3 8 = true := by decide +kernel
private theorem replay3_9 : tableBand 3 9 = true := by decide +kernel
private theorem replay3_10 : tableBand 3 10 = true := by decide +kernel
private theorem replay3_11 : tableBand 3 11 = true := by decide +kernel
private theorem replay3_12 : tableBand 3 12 = true := by decide +kernel
private theorem replay3_13 : tableBand 3 13 = true := by decide +kernel
private theorem replay3_14 : tableBand 3 14 = true := by decide +kernel
private theorem replay3_15 : tableBand 3 15 = true := by decide +kernel
private theorem replay3_16 : tableBand 3 16 = true := by decide +kernel
private theorem replay3_17 : tableBand 3 17 = true := by decide +kernel
private theorem replay3_18 : tableBand 3 18 = true := by decide +kernel
private theorem replay3_19 : tableBand 3 19 = true := by decide +kernel
private theorem replay3_20 : tableBand 3 20 = true := by decide +kernel

private theorem band3 {b : ℕ} (hb : b < 21) : tableBand 3 b = true := by
  interval_cases b
  · exact replay3_0
  · exact replay3_1
  · exact replay3_2
  · exact replay3_3
  · exact replay3_4
  · exact replay3_5
  · exact replay3_6
  · exact replay3_7
  · exact replay3_8
  · exact replay3_9
  · exact replay3_10
  · exact replay3_11
  · exact replay3_12
  · exact replay3_13
  · exact replay3_14
  · exact replay3_15
  · exact replay3_16
  · exact replay3_17
  · exact replay3_18
  · exact replay3_19
  · exact replay3_20

/-- Every permissible fixed product follows a successful lookup in the static tree. -/
theorem fixed_table_contains {a b c d e : ℕ} (ha : a<4) (hb : b<21) (hc : c<19)
    (hd : d<13) (he : e<11) (hcap : 61^a*131^b*251^c*5231^d*21491^e ≤ prefixQuartic 25000000000) :
    quarticFixedTable.contains (61^a*131^b*251^c*5231^d*21491^e) = true := by
  have hband : tableBand a b = true := by
    interval_cases a
    · exact band0 hb
    · exact band1 hb
    · exact band2 hb
    · exact band3 hb
  have hw := (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0<21491) e)).trans hcap
  have hz := (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0<5231) d)).trans hw
  have C := List.all_eq_true.mp hband c (List.mem_range.mpr hc)
  obtain hbad | C := Bool.or_eq_true_iff.mp C
  · exact ((not_lt_of_ge hz) (of_decide_eq_true hbad)).elim
  have D := List.all_eq_true.mp C d (List.mem_range.mpr hd)
  obtain hbad | D := Bool.or_eq_true_iff.mp D
  · exact ((not_lt_of_ge hw) (of_decide_eq_true hbad)).elim
  have E := List.all_eq_true.mp D e (List.mem_range.mpr he)
  exact (Bool.or_eq_true_iff.mp E).resolve_left (fun hh => (not_lt_of_ge hcap) (of_decide_eq_true hh))

/-- Numerical clipping preserves every successful lookup whose scaled value
satisfies the two bounds and the residue test. -/
theorem QuarticFixedTree.mem_collect {b s lo hi yPow residue : ℕ}
    (t : QuarticFixedTree) (hb : t.contains b = true) (hlo : lo ≤ b*s*yPow)
    (hhi : b*s ≤ hi) (hm : b*s%3=residue) : b*s ∈ t.collect s lo hi yPow residue := by
  induction t with
  | empty => simp [contains] at hb
  | node v l r ihl ihr =>
    rcases lt_trichotomy b v with hlt | rfl | hgt
    · have hmem := ihl (by simpa [contains,hlt] using hb)
      have hle := Nat.mul_le_mul_right s hlt.le
      have hw := Nat.mul_le_mul_right yPow hle
      simp only [collect]
      split
      · exact hmem
      · rw [ite_eq_right (by omega)]
        exact List.mem_append_left _ (List.mem_append_left _ hmem)
    · simp [collect,not_lt_of_ge hlo,not_lt_of_ge hhi,hm]
    · have hmem := ihr (by simpa [contains,hgt,not_lt_of_ge hgt.le] using hb)
      have hle := Nat.mul_le_mul_right s hgt.le
      simp only [collect,ite_eq_right (show ¬hi<v*s by omega)]
      split
      · exact hmem
      · exact List.mem_append_right _ hmem

end OddPerfect.FiveThirds
