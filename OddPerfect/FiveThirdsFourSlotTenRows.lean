module

public import OddPerfect.FiveThirdsFourSlotSearch
public meta import OddPerfect.FiveThirdsFourSlotSearch
import Mathlib.Tactic.Eval
/-!
# The four-free-prime numerical certificate

BRANCH_MAP: A1.
Closure: Check every four-base interval for the tail at 61. The two
intermediate lists are evaluated for efficiency, then independently
reconstructed in the kernel before their terminal rows are used.
-/
public section
namespace OddPerfect.FiveThirds.FourSlotTenRows
open FourSlotSearch FourSlotGrid
set_option maxRecDepth 80000
set_option maxHeartbeats 40000000
private abbrev State := ℕ × ℕ × ℕ
private abbrev low : ℕ := 1016666666666666666643302
private abbrev high : ℕ := 1016666666666666697166671
private def step (r : ℕ) (s : State) : List State :=
 if 65*D < 61*s.2.1 then [] else
 (candidates r s.1 s.2.1 s.2.2).flatMap fun p =>
 (bounds p).map (fun z => (p+1,times s.2.1 z.1,hiTimes s.2.2 z.2))
private def admissible (s : State) : Bool := 65*D < 61*s.2.1 || 61*s.2.2 < 65*D
private def scan (r : ℕ) (s : State) := iCheck r s.1 s.2.1 s.2.2
private theorem step_sound {s : State} {r : ℕ} (ha : admissible s) (h : (step (r+1) s).all (scan r)) :
    scan (r+1) s := by
  unfold scan
  rw [iCheck]
  by_cases hl : 65*D < 61*s.2.1
  · simp [hl]
  have hh : ¬ 65*D ≤ 61*s.2.2 := by
    simp [admissible,hl] at ha
    omega
  simp only [hl,hh,↓reduceIte]
  simp only [step,hl,↓reduceIte,List.all_flatMap,List.all_map,scan,Function.comp_def] at h
  apply List.all_eq_true.mpr
  intro p hp
  exact List.all_eq_true.mp h p hp
private def firstLayer : List State := eval% step 4 (5, low, high)
private def secondLayer : List State := eval% firstLayer.flatMap (step 3)
set_option maxRecDepth 80000
set_option maxHeartbeats 40000000
private theorem eq1 : step 4 (5,low,high) = firstLayer := by decide +kernel
private theorem eq2 : firstLayer.flatMap (step 3) = secondLayer := by decide +kernel
private theorem sliceAll {ss : List State} {i n : ℕ} {f : State → Bool}
    (left : ((ss.drop i).take n).all f = true)
    (right : (ss.drop (i+n)).all f = true) : (ss.drop i).all f = true := by
  calc
    _ = (((ss.drop i).take n) ++ (ss.drop i).drop n).all f :=
      congrArg (fun a : List State => a.all f) (List.take_append_drop n (ss.drop i)).symm
    _ = true := by simp only [List.all_append,List.drop_drop,left,right,Bool.true_and]

-- The groups have comparable numbers of admissible third-base choices.
private theorem group1 : ((secondLayer.drop 0).take 2).all (scan 2) = true := by decide +kernel
private theorem group2 : ((secondLayer.drop 2).take 18).all (scan 2) = true := by decide +kernel
private theorem group3 : ((secondLayer.drop 20).take 44).all (scan 2) = true := by decide +kernel
private theorem group4 : ((secondLayer.drop 64).take 5).all (scan 2) = true := by decide +kernel
private theorem group5 : ((secondLayer.drop 69).take 40).all (scan 2) = true := by decide +kernel
private theorem group6 : ((secondLayer.drop 109).take 19).all (scan 2) = true := by decide +kernel
private theorem group7 : ((secondLayer.drop 128).take 18).all (scan 2) = true := by decide +kernel
private theorem group8 : ((secondLayer.drop 146).take 44).all (scan 2) = true := by decide +kernel
private theorem group9 : ((secondLayer.drop 190).take 5).all (scan 2) = true := by decide +kernel
private theorem group10 : ((secondLayer.drop 195).take 40).all (scan 2) = true := by decide +kernel
private theorem group11 : (secondLayer.drop 235).all (scan 2) = true := by decide +kernel

private theorem terminals : secondLayer.all (scan 2) = true := by
  change (secondLayer.drop 0).all (scan 2) = true
  apply sliceAll (i:=0) (n:=2) group1
  apply sliceAll (i:=2) (n:=18) group2
  apply sliceAll (i:=20) (n:=44) group3
  apply sliceAll (i:=64) (n:=5) group4
  apply sliceAll (i:=69) (n:=40) group5
  apply sliceAll (i:=109) (n:=19) group6
  apply sliceAll (i:=128) (n:=18) group7
  apply sliceAll (i:=146) (n:=44) group8
  apply sliceAll (i:=190) (n:=5) group9
  apply sliceAll (i:=195) (n:=40) group10
  exact group11

/-- The complete four-slot check at the outward-rounded initial limits. -/
theorem checked : iCheck 4 5 1016666666666666666643302 1016666666666666697166671 = true := by
  change scan 4 (5,low,high) = true
  apply step_sound (by decide +kernel)
  rw [eq1]
  apply List.all_eq_true.mpr
  intro s hs
  have lower : firstLayer.all admissible = true := by decide +kernel
  apply step_sound (List.all_eq_true.mp lower s hs)
  apply List.all_eq_true.mpr
  intro st hst
  exact List.all_eq_true.mp terminals st (eq2 ▸ List.mem_flatMap.mpr ⟨s,hs,hst⟩)

end OddPerfect.FiveThirds.FourSlotTenRows
