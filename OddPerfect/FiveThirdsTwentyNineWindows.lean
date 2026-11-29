module

public import OddPerfect.FiveThirdsTwentyNineFinite
public import OddPerfect.FiveThirdsIntervalWindows

/-!
# Independently certifiable intervals for the least free prime 29

BRANCH_MAP: A1.
Closure: a checked partition of the third primes and the penultimate-prime
intervals suffices for each of the 38 exact second-prime checks. The pair
(29,251) keeps its tighter initial endpoints throughout the calculation.
-/
public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

@[expose] def start29 (b : ℕ) : List Frame :=
  prefixFrames (choose29 b) b [29,b] (if b=251 then lower251 else prefixLower)
    (if b=251 then upper251 else prefixUpper)

@[expose] def frames29 (b : ℕ) : List Frame := frontier (choose29 b) 1 2 (start29 b)

@[expose] def label29 (b : ℕ) (rows : List Frame) : List (ℕ × Frame) :=
  rows.map (fun row => (b,row))

/-- A proof may supply independently generated lists. The two equalities
require those lists to match the exact frontier and every required window. -/
theorem pairCheck29_of_windows {b : ℕ} {rows : List Frame} {windows : List ((ℕ × Frame) × ℕ)}
    (front : frames29 b=rows) (guard : automaticGuards (choose29 b) 1 2 (start29 b))
    (layout : rowWindows (label29 b rows)=windows) (guards : (label29 b rows).all windowGuard)
    (checked : windows.all (windowTerminal choose29)) : pairCheck29 b=true := by
  have h := window_table_certificate layout guards checked
  have last : rows.all (frameCheck (choose29 b) (fun _ => false) 2) := by
    simpa only [label29,List.all_map,Function.comp_def] using h
  rw [automaticGuards_eq] at guard
  rw [pairCheck29,prefixCheck_eq]
  exact frontier_certificate guard front last

end OddPerfect.FiveThirds.EightTerminal
