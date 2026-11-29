module

public import OddPerfect.FiveThirdsEightFortyOneParameters
public import OddPerfect.FiveThirdsEightPairChecks
public import OddPerfect.FiveThirdsIntervalWindows
meta import OddPerfect.FiveThirdsEightFortyOneParameters
meta import OddPerfect.FiveThirdsEightPairChecks
meta import OddPerfect.FiveThirdsIntervalWindows
import Mathlib.Tactic.Eval

/-!
# Penultimate-prime intervals after the leading free primes 41 and 71

BRANCH_MAP: A1.
Closure: reduce this pair to an explicit list of intervals for the fourth
free prime, with each interval tested independently.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal.FortyOneWindows
open SpoofBox IntervalCheck

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 20000000

private def rows : List (ℕ × Frame) :=
  eval% (pairFrontier choose41 41 71).map fun f => (71,f)

/-- Each entry contains one third-prime state and a window for the fourth prime. -/
@[expose] def entries : List ((ℕ × Frame) × ℕ) :=
  eval% rowWindows ((pairFrontier choose41 41 71).map fun f => (71,f))

private theorem correct_rows : (pairFrontier choose41 41 71).map (fun f => (71,f)) = rows :=
  by decide +kernel

private theorem correct_entries : rowWindows rows = entries := by decide +kernel
private theorem row_guards : rows.all windowGuard := by decide +kernel
private theorem start_guards : automaticGuards (choose41 71) 1 2 (pairStart choose41 41 71) :=
  by decide +kernel

/-- Extend a verified initial segment by an adjacent segment of the same table. -/
theorem extendInitial {α : Type*} {xs : List α} {p : α → Bool} {i k : ℕ}
    (ha : (xs.take i).all p) (hb : ((xs.drop i).take k).all p) :
    (xs.take (i+k)).all p := by
  simp only [List.take_add,List.all_append,ha,hb,Bool.true_and]

private theorem labelled_pair_closed {a b : ℕ} {choose : ℕ → ℕ → List (Ratio × Ratio)}
    {states : List Frame} {table : List (ℕ × Frame)}
    (he : pairFrontier choose a b = states)
    (hr : states.map (fun f => (b,f)) = table)
    (hg : automaticGuards (choose b) 1 2 (pairStart choose a b))
    (ht : table.all (fun row => frameCheck (choose row.1) (fun _=>false) 2 row.2)) :
    prefixCheck (choose b) b 3 [a,b] prefixLower prefixUpper := by
  apply certified_pair (a:=a) (b:=b) (choose:=choose) he hg
  apply List.all_eq_true.mpr
  intro f hf
  have hm : (b,f)∈table := hr ▸ List.mem_map.mpr ⟨f,hf,rfl⟩
  have checked := List.all_eq_true.mp ht (b,f) hm
  unfold fastPair
  rw [automaticCheck_eq]
  exact checked

/-- Closing every certified window eliminates the entire prime pair. -/
theorem excluded_of_windows {u P : ℕ} {xs : List ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀q∈u.primeFactors, q%3=2) (hP : P∈u.primeFactors)
    (hbig : 10^31<P) (hlen : xs.length=3) (ht : entries.all (windowTerminal choose41)) :
    freeBases u P ≠ 41::71::xs := by
  apply no_pair_41 hu hsq h hs hP hbig hlen
  exact labelled_pair_closed (a:=41) (b:=71) (choose:=choose41)
    (states:=pairFrontier choose41 41 71) (table:=rows) rfl correct_rows start_guards
    (window_table_certificate (choose:=choose41) (rows:=rows) (stored:=entries) correct_entries row_guards ht)

end OddPerfect.FiveThirds.EightTerminal.FortyOneWindows
