module

public import OddPerfect.FiveThirdsIntervalAutomatic

/-!
# Bounded penultimate-prime intervals

BRANCH_MAP: A1.
Closure: split long two-prime subtrees into intervals of 6000 integers and
certify that the intervals cover every candidate penultimate prime.
-/

public section
namespace OddPerfect.FiveThirds.IntervalCheck
open SpoofBox

private theorem candidate_iff {p l c : ℕ} : p∈candidates l c ↔
    l<p ∧ p≤c ∧ p%6=5 ∧ p≠131 ∧ p≠21491 ∧ primePass p = true := by
  constructor
  · intro hp
    obtain ⟨hm,hbool⟩ := List.mem_filter.mp hp
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hbool
    exact ⟨hbool.1.1.1.1,hbool.1.1.1.2,by omega,hbool.1.1.2,hbool.1.2,hbool.2⟩
  · rintro ⟨hlo,hhi,h6,h131,hr,hs⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨p/6-(l+1)/6,List.mem_range.mpr (by omega),by omega⟩,?_⟩
    simp [hlo,hhi,h131,hr,hs]

@[expose] def twoFloor (s : Frame) : ℕ :=
  let lo := frameLower s
  max (lo.num/(lo.den-lo.num)) s.1

@[expose] def twoCap (s : Frame) : ℕ :=
  let hi := frameUpper s
  max 2 (2*hi.den/(hi.den-hi.num))

/-- An index range of 6000 contains at most one thousand residue-five bases. -/
@[expose] def twoWindows (s : Frame) : ℕ :=
  if above (frameLower s) then 0 else (twoCap s-twoFloor s+5999)/6000

@[expose] def windowCheck (pick : ℕ → List (Ratio × Ratio)) (keep : List ℕ → Bool) (s : Frame) (i : ℕ) : Bool :=
  let l := twoFloor s
  let c := twoCap s
  (candidates (l+6000*i) (min c (l+6000*(i+1)))).all fun p =>
    (pick p).all fun z => automaticCheck pick keep 1 p (mulR (frameLower s) z.1)
      (mulR (frameUpper s) z.2) (p::s.2.2.2)

/-- Kernel checks can certify the separate penultimate-prime ranges independently. -/
theorem windows_certificate {pick : ℕ → List (Ratio × Ratio)} {keep : List ℕ → Bool} {s : Frame}
    (hg : above (frameLower s) || !above (frameUpper s))
    (ht : (List.range (twoWindows s)).all (windowCheck pick keep s)) :
    frameCheck pick keep 2 s := by
  unfold frameCheck
  rw [← automaticCheck_eq,automaticCheck]
  by_cases hl : above (frameLower s)
  · simp [hl]
  have hh : ¬above (frameUpper s) := by simpa [hl] using hg
  simp only [hl,hh,Bool.false_eq_true,↓reduceIte,Nat.reduceAdd,Nat.one_ne_zero,false_and]
  change (candidates (twoFloor s) (twoCap s)).all _ = true
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hlp,hpc,hp6,hp131,hpr,hpass⟩ := candidate_iff.mp hp
  let i := (p-twoFloor s-1)/6000
  have hi : i<twoWindows s := by
    simp only [twoWindows,hl,Bool.false_eq_true,↓reduceIte]
    dsimp [i]; omega
  have hpart : p∈candidates (twoFloor s+6000*i) (min (twoCap s) (twoFloor s+6000*(i+1))) :=
    candidate_iff.mpr ⟨by dsimp [i]; omega,by dsimp [i]; omega,hp6,hp131,hpr,hpass⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp ht i (List.mem_range.mpr hi)) p hpart

/-- Windows for a flattened table labelled by the second free prime. -/
@[expose] def rowWindows (rows : List (ℕ × Frame)) : List ((ℕ × Frame) × ℕ) :=
  rows.flatMap fun row => (List.range (twoWindows row.2)).map fun i => (row,i)

@[expose] def windowGuard (row : ℕ × Frame) : Bool :=
  above (frameLower row.2) || !above (frameUpper row.2)

@[expose] def windowTerminal (choose : ℕ → ℕ → List (Ratio × Ratio)) (entry : (ℕ × Frame) × ℕ) : Bool :=
  windowCheck (choose entry.1.1) (fun _ => false) entry.1.2 entry.2

set_option maxHeartbeats 1000000 in
/-- Turn independently checked prime intervals into the original frame verdicts. -/
theorem window_table_certificate {choose : ℕ → ℕ → List (Ratio × Ratio)}
    {rows : List (ℕ × Frame)} {stored : List ((ℕ × Frame) × ℕ)}
    (he : rowWindows rows = stored) (hg : rows.all windowGuard)
    (ht : stored.all (windowTerminal choose)) :
    rows.all (fun row => frameCheck (choose row.1) (fun _ => false) 2 row.2) := by
  rw [List.all_eq_true] at hg ht ⊢
  intro row hr
  have guard : (above (frameLower row.2) || !above (frameUpper row.2)) = true := hg row hr
  have checked : (List.range (twoWindows row.2)).all (windowCheck (choose row.1) (fun _ => false) row.2) = true := by
    rw [List.all_eq_true]
    intro i hi
    have mapped : (row,i) ∈ (List.range (twoWindows row.2)).map (fun j => (row,j)) :=
      List.mem_map.mpr ⟨i,hi,rfl⟩
    have hm : (row,i) ∈ rowWindows rows := List.mem_flatMap.mpr ⟨row,hr,mapped⟩
    rw [he] at hm
    exact ht (row,i) hm
  exact windows_certificate (pick:=choose row.1) (keep:=fun _ => false) (s:=row.2) guard checked

end OddPerfect.FiveThirds.IntervalCheck
