module

public import OddPerfect.FiveThirdsFourSlotSearch
import all OddPerfect.FiveThirdsFourSlotSearch
import all OddPerfect.FiveThirdsFourSlotGrid
import all OddPerfect.FiveThirdsLength53Intervals

/-!
# Initial exponent intervals for the final four-slot search

BRANCH_MAP: A1.
Closure: A proven exponent cover at an initial segment of the sorted prime
bases may be followed by the general four-slot search on the remaining bases.
-/

public section
namespace OddPerfect.FiveThirds.FourSlotPrefix
open FourSlotGrid FourSlotSearch Length53Intervals

abbrev State := ℕ × ℕ × ℕ

/-- A frame above the target is already impossible. Otherwise use its upper
endpoint to bound the next base, and store the two new rounded endpoints. -/
@[expose] def children (table : ℕ → List (ℕ × ℕ)) (r : ℕ) (s : State) : List State :=
  if 65*D < 61*s.2.1 then [] else
    (candidates r s.1 s.2.1 s.2.2).flatMap fun p =>
      (table p).map (fun z => (p+1,times s.2.1 z.1,hiTimes s.2.2 z.2))

@[expose] def guard (s : State) : Bool := 65*D < 61*s.2.1 || 61*s.2.2 < 65*D

/-- Check the first d bases with the supplied table and the last k bases
with the previously verified search. -/
@[expose] def prefixCheck (table : ℕ → List (ℕ × ℕ)) : ℕ → ℕ → State → Bool
  | 0,k,s => iCheck k s.1 s.2.1 s.2.2
  | d+1,k,s => guard s && (children table (d+k+1) s).all (prefixCheck table d k)

theorem prefixCheck_sound {table : ℕ → List (ℕ × ℕ)}
    (cover : ∀ {p e : ℕ}, 1 < p → 4 ≤ e → (e%6=0 ∨ e%6=4) →
      ∃ z ∈ table p, val z.1 ≤ componentAbundancy p e ∧ componentAbundancy p e ≤ val z.2)
    (e : ℕ → ℕ) {xs : List ℕ} {d k : ℕ} {s : State}
    (sorted : xs.Pairwise (· < ·)) (first : ∀ p ∈ xs, s.1 ≤ p)
    (good : ∀ p ∈ xs, p.Prime ∧ p%6=5 ∧ 4≤e p ∧ (e p%6=0 ∨ e p%6=4))
    (len : xs.length=d+k) (cert : prefixCheck table d k s = true)
    (lower : val s.2.1 * (xs.map (fun p => componentAbundancy p (e p))).prod ≤ (65/61:ℚ))
    (upper : (65/61:ℚ) ≤ val s.2.2 * (xs.map (fun p => componentAbundancy p (e p))).prod) : False := by
  induction d generalizing s xs with
  | zero => exact iCheck_sound e sorted first good (by simpa using len) cert lower upper
  | succ d ih =>
    cases xs with
    | nil => simp only [List.length_nil] at len; omega
    | cons p tail =>
      obtain ⟨after,tailSorted⟩ := List.pairwise_cons.mp sorted
      obtain ⟨pr,res,ht,mod⟩ := good p List.mem_cons_self
      change val s.2.1 * prodI e (p::tail) ≤ T at lower
      change T ≤ val s.2.2 * prodI e (p::tail) at upper
      have low : 61*s.2.1 < 65*D := by
        by_contra! large
        have ne : 61*s.2.1 ≠ 65*D := fun eq =>
          (by decide +kernel : ¬61 ∣ 65*D) (eq ▸ dvd_mul_right 61 s.2.1)
        exact (target_lt_val (show 65*D < 61*s.2.1 by omega)).not_ge
          ((le_mul_of_one_le_right (val_nonneg _) (prod_one_le e (p::tail))).trans lower)
      simp only [prefixCheck,Bool.and_eq_true] at cert
      obtain ⟨bounded,rows⟩ := cert
      have high : 61*s.2.2 < 65*D := by
        simpa only [guard,decide_eq_false (not_lt.mpr low.le),Bool.false_or,decide_eq_true_eq] using bounded
      have tailOne := prod_one_le e tail
      have L : val s.2.1 * I p (e p) ≤ T := by
        rw [show prodI e (p::tail) = I p (e p) * prodI e tail from rfl,← mul_assoc] at lower
        exact (le_mul_of_one_le_right (mul_nonneg (val_nonneg _)
          (zero_le_one.trans (one_le_componentAbundancy ..))) tailOne).trans lower
      have U : T ≤ val s.2.2 * H p ^ (d+k+1) := upper.trans (mul_le_mul_of_nonneg_left
        (prod_cap pr.one_lt (fun q hq => by
          rcases List.mem_cons.mp hq with rfl|m
          · rfl
          · exact (after q m).le) (by omega)) (val_nonneg _))
      have member : p ∈ candidates (d+k+1) s.1 s.2.1 s.2.2 := List.mem_filter.mpr
        ⟨mem_progression (max_le (first p List.mem_cons_self)
          (lower_endpoint pr.one_lt (by omega) L low)) (upper_endpoint pr.one_lt high U) res,
          sieve_prime pr⟩
      obtain ⟨z,hz,lz,uz⟩ := cover pr.one_lt ht mod
      have frame : (p+1,times s.2.1 z.1,hiTimes s.2.2 z.2) ∈ children table (d+k+1) s := by
        rw [children,ite_eq_right (not_lt.mpr low.le)]
        exact List.mem_flatMap.mpr ⟨p,member,List.mem_map.mpr ⟨z,hz,rfl⟩⟩
      have l := (times_le s.2.1 z.1).trans (mul_le_mul_of_nonneg_left lz (val_nonneg _))
      have u := (mul_le_mul_of_nonneg_left uz (val_nonneg s.2.2)).trans (le_hiTimes s.2.2 z.2)
      refine ih (s := (p+1,times s.2.1 z.1,hiTimes s.2.2 z.2)) tailSorted (fun q hq => after q hq) (fun q hq => good q (List.mem_cons_of_mem _ hq))
        (by simp only [List.length_cons] at len; omega) (List.all_eq_true.mp rows _ frame) ?_ ?_
      · exact (mul_le_mul_of_nonneg_right l (zero_le_one.trans tailOne)).trans
          (by simpa only [prodI,List.map_cons,List.prod_cons,mul_assoc] using lower)
      · exact (by simpa only [prodI,List.map_cons,List.prod_cons,mul_assoc] using upper :
          T ≤ val s.2.2 * I p (e p) * prodI e tail).trans
          (mul_le_mul_of_nonneg_right u (zero_le_one.trans tailOne))


/-- Verify two levels using separately computed lists whose expansions are proved. -/
theorem two_levels {table : ℕ → List (ℕ × ℕ)} {α : Type} (starts : List α)
    (start : α → State) (layerOne layerTwo : List State)
    (first : (starts.flatMap fun z => children table 4 (start z)) = layerOne)
    (second : layerOne.flatMap (children table 3) = layerTwo)
    (initial : starts.all (fun z => guard (start z)) = true) (guards : layerOne.all guard = true)
    (pass : layerTwo.all (prefixCheck table 0 2) = true) {z : α} (hz : z ∈ starts) :
    prefixCheck table 2 2 (start z) = true := by
  change (guard (start z) && (children table 4 (start z)).all (prefixCheck table 1 2)) = true
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mp initial z hz,List.all_eq_true.mpr ?_⟩
  intro u hu
  have member : u ∈ layerOne := first ▸ List.mem_flatMap.mpr ⟨z,hz,hu⟩
  change (guard u && (children table 3 u).all (prefixCheck table 0 2)) = true
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mp guards u member,List.all_eq_true.mpr ?_⟩
  intro v hv
  exact List.all_eq_true.mp pass v (second ▸ List.mem_flatMap.mpr ⟨u,member,hv⟩)

theorem join {ss : List State} {f : State → Bool} {i n : ℕ}
    (left : ((ss.drop i).take n).all f = true) (right : (ss.drop (i+n)).all f = true) :
    (ss.drop i).all f = true := by
  calc
    _ = (((ss.drop i).take n) ++ (ss.drop i).drop n).all f :=
      congrArg (fun a : List State => a.all f) (List.take_append_drop n (ss.drop i)).symm
    _ = true := by simp only [List.all_append,List.drop_drop,left,right,Bool.true_and]

end OddPerfect.FiveThirds.FourSlotPrefix
