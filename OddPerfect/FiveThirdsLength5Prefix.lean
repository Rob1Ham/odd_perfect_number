module

public import OddPerfect.FiveThirdsFourSlotPrefix
public meta import OddPerfect.FiveThirdsFourSlotPrefix
import Mathlib.Tactic.Eval
import all OddPerfect.FiveThirdsFourSlotSearch
import all OddPerfect.FiveThirdsFourSlotGrid
import all OddPerfect.FiveThirdsLength53Intervals

/-!
# Initial exponent intervals for the length-five support

BRANCH_MAP: A1.
Closure: At most two extra prime bases need exponent intervals specific to
length five. After fixing these in increasing order, the general four-slot
checker verifies every remaining exponent and prime size.
-/

public section
namespace OddPerfect.FiveThirds.Length5Grid
open FourSlotGrid FourSlotSearch Length53Intervals

abbrev State := ℕ × ℕ × ℕ

/-- Resolve the first positive exponent at 131 and enclose all larger ones. -/
@[expose] def fixedBins := exponentBounds 131 [4] 6

@[expose] def startLower (z : ℕ × ℕ) := times (times (lowH 61 190) z.1) (lowH 21491 4)
@[expose] def startUpper (z : ℕ × ℕ) :=
  hiTimes (hiTimes (hiTimes (lim 61) z.2) (lim 21491)) (lim (10^32))
@[expose] def start (z : ℕ × ℕ) : State := (5,startLower z,startUpper z)

/-- Each final bin includes all larger exponents. -/
@[expose] def bins (p : ℕ) : List (ℕ × ℕ) :=
  if 281 < p then exponentBounds p [] 4
  else if [29,41,47].contains p then exponentBounds p [4,6] 10
  else if [59,71,131,251,257,281].contains p then exponentBounds p [4] 6
  else exponentBounds p [] 4

theorem bins_cover {p e : ℕ} (hp : 1 < p) (he : 4 ≤ e) (hr : e%6=0 ∨ e%6=4) :
    ∃ z ∈ bins p, val z.1 ≤ componentAbundancy p e ∧ componentAbundancy p e ≤ val z.2 := by
  unfold bins
  split
  · exact exponentBounds_cover hp _ _ (.inr he)
  split
  · apply exponentBounds_cover hp
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  split
  · apply exponentBounds_cover hp
    simp only [List.mem_singleton]
    omega
  · exact exponentBounds_cover hp _ _ (.inr he)

abbrev children := FourSlotPrefix.children bins
abbrev guard := FourSlotPrefix.guard
abbrev prefixCheck := FourSlotPrefix.prefixCheck bins



set_option maxRecDepth 80000
set_option maxHeartbeats 40000000

-- These closed lists are used only after the kernel verifies both expansions.
@[expose] def layerOne : List State := eval% fixedBins.flatMap fun z => children 4 (start z)
@[expose] def layerTwo : List State := eval% layerOne.flatMap (children 3)
private theorem first_eq : (fixedBins.flatMap fun z => children 4 (start z)) = layerOne := by decide +kernel
private theorem second_eq : layerOne.flatMap (children 3) = layerTwo := by decide +kernel

@[expose] def group (i n : ℕ) : Bool := ((layerTwo.drop i).take n).all (prefixCheck 0 2)
@[expose] def rest (i : ℕ) : Bool := (layerTwo.drop i).all (prefixCheck 0 2)

theorem joinGroups {i n : ℕ} (left : group i n = true) (right : rest (i+n) = true) :
    rest i = true := by
  exact FourSlotPrefix.join (ss:=layerTwo) (f:=prefixCheck 0 2) (i:=i) (n:=n) left right

private theorem all_guards : layerOne.all guard = true := by decide +kernel
private theorem start_guards : fixedBins.all (fun z => guard (start z)) = true := by decide +kernel

theorem complete_frontier (pass : rest 0 = true) {z : ℕ × ℕ} (hz : z ∈ fixedBins) :
    prefixCheck 2 2 (start z) = true :=
  FourSlotPrefix.two_levels (table:=bins) fixedBins start layerOne layerTwo first_eq second_eq
    start_guards all_guards pass hz

end OddPerfect.FiveThirds.Length5Grid
