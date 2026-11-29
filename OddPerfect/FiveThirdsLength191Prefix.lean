module

public import OddPerfect.FiveThirdsFourSlotPrefix
public meta import OddPerfect.FiveThirdsFourSlotPrefix
import Mathlib.Tactic.Eval
import all OddPerfect.FiveThirdsFourSlotSearch
import all OddPerfect.FiveThirdsFourSlotGrid
import all OddPerfect.FiveThirdsLength53Intervals

/-!
# Initial exponent intervals for the length-191 support

BRANCH_MAP: A1.
Closure: At most two extra prime bases need exponent intervals specific to
length 191. After fixing these in increasing order, the general four-slot
checker verifies every remaining exponent and prime size.
-/

public section
namespace OddPerfect.FiveThirds.Length191Grid
open FourSlotGrid FourSlotSearch Length53Intervals

abbrev State := ℕ × ℕ × ℕ

/-- An admissible length at 61 is at least 191. The other lower factor only
uses exponent four at the mandatory prime 6113. -/
@[expose] def startLower := times (lowH 61 190) (lowH 6113 4)

@[expose] def startUpper :=
  hiTimes (hiTimes (hiTimes (lim 61) (lim 6113)) (lim 119843358506928431)) (lim (10^32))

@[expose] def start : State := (5,startLower,startUpper)

/-- Each final bin includes all larger exponents. -/
@[expose] def bins (p : ℕ) : List (ℕ × ℕ) :=
  if 449 < p then exponentBounds p [] 4
  else if p = 23 then exponentBounds p [4,6,10] 12
  else if p = 29 then exponentBounds p [4,6] 10
  else if [41,47,89,101,113,431,443,449].contains p then exponentBounds p [4] 6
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
@[expose] def layerOne : List State := eval% children 4 start
@[expose] def layerTwo : List State := eval% layerOne.flatMap (children 3)
private theorem first_eq : children 4 start = layerOne := by decide +kernel
private theorem second_eq : layerOne.flatMap (children 3) = layerTwo := by decide +kernel

@[expose] def group (i n : ℕ) : Bool := ((layerTwo.drop i).take n).all (prefixCheck 0 2)
@[expose] def rest (i : ℕ) : Bool := (layerTwo.drop i).all (prefixCheck 0 2)

theorem joinGroups {i n : ℕ} (left : group i n = true) (right : rest (i+n) = true) :
    rest i = true := by
  exact FourSlotPrefix.join (ss:=layerTwo) (f:=prefixCheck 0 2) (i:=i) (n:=n) left right

private theorem all_guards : layerOne.all guard = true := by decide +kernel
private theorem start_guard : [start].all guard = true := by decide +kernel
private theorem start_eq : ([start].flatMap fun z => children 4 z) = layerOne := by
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact first_eq

theorem complete_frontier (pass : rest 0 = true) : prefixCheck 2 2 start = true :=
  FourSlotPrefix.two_levels (table:=bins) [start] id layerOne layerTwo start_eq second_eq
    start_guard all_guards pass (List.mem_singleton_self start)

end OddPerfect.FiveThirds.Length191Grid
