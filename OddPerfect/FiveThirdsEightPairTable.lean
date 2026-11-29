module

public import OddPerfect.FiveThirdsEightPrefixInterval

/-!
# Certifying tables of second free prime bases

BRANCH_MAP: A1.
Closure: specialize a batch of independently checked three-base subtrees
to each of its fixed leading prime pairs.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

@[expose] def pairStart (choose : ℕ → ℕ → List (Ratio × Ratio)) (a b : ℕ) : List Frame :=
  prefixFrames (choose b) b [a,b] prefixLower prefixUpper

@[expose] def pairFrontier (choose : ℕ → ℕ → List (Ratio × Ratio)) (a b : ℕ) : List Frame :=
  frontier (choose b) 1 2 (pairStart choose a b)

@[expose] def pairTerminal (choose : ℕ → ℕ → List (Ratio × Ratio)) (b : ℕ) (s : Frame) : Bool :=
  lastSlotCheck (choose b) (fun _ => false) 2 s.1 (frameLower s) (frameUpper s) s.2.2.2

/-- An intermediate table checked against the frontier can certify several
second prime bases in one finite calculation. -/
theorem checked_pair_table {choose : ℕ → ℕ → List (Ratio × Ratio)} {a : ℕ} {bs : List ℕ} {rows : List (ℕ × List Frame)} {b : ℕ}
    (hb : b∈bs) (he : bs.map (fun p => (p,pairFrontier choose a p)) = rows)
    (hg : bs.all (fun p => frontierGuards (choose p) 1 2 (pairStart choose a p)))
    (ht : rows.all (fun row => row.2.all (pairTerminal choose row.1))) :
    prefixCheck (choose b) b 3 [a,b] prefixLower prefixUpper := by
  have hm : (b,pairFrontier choose a b) ∈ rows := he ▸ List.mem_map.mpr ⟨b,hb,rfl⟩
  have hrow := List.all_eq_true.mp ht _ hm
  have hspec : pairTerminal choose b = frameCheck (choose b) (fun _ => false) 2 := by
    funext s
    exact lastSlotCheck_eq _ _ 2 _ _ _ _
  change (pairFrontier choose a b).all (pairTerminal choose b) = true at hrow
  rw [hspec] at hrow
  rw [prefixCheck_eq]
  exact frontier_certificate (List.all_eq_true.mp hg b hb) (Eq.refl (pairFrontier choose a b)) hrow

end OddPerfect.FiveThirds.EightTerminal
