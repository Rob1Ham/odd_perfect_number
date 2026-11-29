module

public import OddPerfect.FiveThirdsIntervalCover

/-!
# Splitting a finite interval proof at intermediate prime bases

BRANCH_MAP: A1.
Closure: A verified list of intermediate states may replace the first levels
of the sorted prime enumeration.
-/

public section
namespace OddPerfect.FiveThirds.IntervalCheck
open SpoofBox

/-- Last prime, two rational endpoints, and reversed prefix. Natural-number
tuples can be quoted directly when a finite frontier is precomputed. -/
abbrev Frame := ℕ × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ

@[expose] def frame (p : ℕ) (lo hi : Ratio) (rev : List ℕ) : Frame :=
  (p,(lo.num,lo.den),(hi.num,hi.den),rev)

@[expose] def frameLower (s : Frame) : Ratio := ⟨s.2.1.1,s.2.1.2⟩
@[expose] def frameUpper (s : Frame) : Ratio := ⟨s.2.2.1.1,s.2.2.1.2⟩

@[expose] def frameCheck (pick : ℕ → List (Ratio × Ratio)) (keep : List ℕ → Bool)
    (slots : ℕ) (s : Frame) : Bool :=
  partialIndexCheck pick keep slots s.1 (frameLower s) (frameUpper s) s.2.2.2

@[expose] def stepGuard (slots : ℕ) (s : Frame) : Bool :=
  let lo := frameLower s
  let hi := frameUpper s
  if above lo then true else if above hi then false else
  let l := lo.num/(lo.den-lo.num)
  let cap := max 2 (slots*hi.den/(hi.den-hi.num))
  (l ≤ s.1 || above (mulR lo (finite l 1))) && below (mulR hi (powR (up (cap+1)) slots))

@[expose] def nextFrames (pick : ℕ → List (Ratio × Ratio)) (slots : ℕ) (s : Frame) :
    List Frame :=
  let lo := frameLower s
  let hi := frameUpper s
  if above lo then [] else
  let l := lo.num/(lo.den-lo.num)
  let cap := max 2 (slots*hi.den/(hi.den-hi.num))
  (candidates (max l s.1) cap).flatMap fun p =>
    (pick p).map fun z => frame p (mulR lo z.1) (mulR hi z.2) (p::s.2.2.2)

private theorem step_sound {pick : ℕ → List (Ratio × Ratio)} {keep : List ℕ → Bool}
    {n : ℕ} {s : Frame} (h : stepGuard (n+1) s)
    (ht : (nextFrames pick (n+1) s).all (frameCheck pick keep n)) :
    frameCheck pick keep (n+1) s := by
  unfold frameCheck
  rw [partialIndexCheck]
  by_cases hl : above (frameLower s)
  · simp [hl]
  by_cases hh : above (frameUpper s)
  · simp [stepGuard,hl,hh] at h
  simp only [stepGuard,hl,hh,Bool.false_eq_true,↓reduceIte] at h
  simp only [hl,hh,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true]
  refine ⟨by simpa only [Bool.and_eq_true] using h,?_⟩
  simp only [nextFrames,hl,Bool.false_eq_true,↓reduceIte,List.all_flatMap,List.all_map] at ht
  exact ht

@[expose] def frontier (pick : ℕ → List (Ratio × Ratio)) : ℕ → ℕ → List Frame → List Frame
  | 0, _, ss => ss
  | depth+1, n, ss => frontier pick depth n (ss.flatMap (nextFrames pick (depth+n+1)))

@[expose] def frontierGuards (pick : ℕ → List (Ratio × Ratio)) : ℕ → ℕ → List Frame → Bool
  | 0, _, _ => true
  | depth+1, n, ss => ss.all (stepGuard (depth+n+1)) &&
    frontierGuards pick depth n (ss.flatMap (nextFrames pick (depth+n+1)))

/-- Validate the cutoffs through the chosen depth, the intermediate states,
and every remaining subtree. -/
theorem frontier_certificate {pick : ℕ → List (Ratio × Ratio)} {keep : List ℕ → Bool}
    {depth n : ℕ} {ss stored : List Frame} (hg : frontierGuards pick depth n ss)
    (hs : frontier pick depth n ss = stored) (ht : stored.all (frameCheck pick keep n)) :
    ss.all (frameCheck pick keep (depth+n)) := by
  subst stored
  induction depth generalizing ss with
  | zero => simpa only [Nat.zero_add,frontier] using ht
  | succ d ih =>
    simp only [frontierGuards,Bool.and_eq_true] at hg
    obtain ⟨h1,h2⟩ := hg
    have h := ih h2 ht
    rw [Nat.succ_add]
    apply List.all_eq_true.mpr
    intro s hm
    apply step_sound (List.all_eq_true.mp h1 s hm)
    apply List.all_eq_true.mpr
    intro q hq
    exact List.all_eq_true.mp h q (List.mem_flatMap.mpr ⟨s,hm,hq⟩)

end OddPerfect.FiveThirds.IntervalCheck
