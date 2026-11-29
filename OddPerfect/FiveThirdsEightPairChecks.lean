module

public import OddPerfect.FiveThirdsEightPairTable
public import OddPerfect.FiveThirdsIntervalAutomatic

/-!
# Separate certificates for leading prime pairs

BRANCH_MAP: A1.
Closure: certify one preassigned prime pair at a time, with reusable proofs
for small fragments of its frozen table.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

@[expose] def fastPair (choose : ℕ → ℕ → List (Ratio × Ratio)) (b : ℕ) (s : Frame) : Bool :=
  automaticCheck (choose b) (fun _ => false) 2 s.1 (frameLower s) (frameUpper s) s.2.2.2

theorem joinChecks {α : Type*} {xs : List α} {p : α → Bool} {i k : ℕ}
    (ha : ((xs.drop i).take k).all p) (hb : (xs.drop (i+k)).all p) : (xs.drop i).all p := by
  calc
    _ = ((xs.drop i).take k ++ (xs.drop i).drop k).all p :=
      congrArg (fun ys : List α => ys.all p) (List.take_append_drop k (xs.drop i)).symm
    _ = true := by simp only [List.all_append,List.drop_drop,ha,hb,Bool.true_and]

theorem certified_pair {a b : ℕ} {choose : ℕ → ℕ → List (Ratio × Ratio)} {states : List Frame}
    (he : pairFrontier choose a b = states)
    (hg : automaticGuards (choose b) 1 2 (pairStart choose a b))
    (ht : states.all (fastPair choose b)) :
    prefixCheck (choose b) b 3 [a,b] prefixLower prefixUpper := by
  have eq : fastPair choose b = frameCheck (choose b) (fun _ => false) 2 := by
    funext s
    exact automaticCheck_eq _ _ 2 _ _ _ _
  rw [eq] at ht
  rw [automaticGuards_eq] at hg
  rw [prefixCheck_eq]
  exact frontier_certificate hg he ht

end OddPerfect.FiveThirds.EightTerminal
