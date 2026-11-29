module

public import OddPerfect.FiveThirdsIntervalCover
import Mathlib.Tactic.Ring

/-!
# Skipping empty intervals at the last free prime

BRANCH_MAP: A1.
Closure: certify the same partial abundancy search while discharging empty
last-prime intervals by an arithmetic identity.
-/

public section

namespace OddPerfect.FiveThirds.IntervalCheck
open SpoofBox

private theorem lower_auto {lo : Ratio} {last : ℕ} (h : lo.num < lo.den) :
    let low := lo.num / (lo.den-lo.num)
    (decide (low ≤ last) || above (mulR lo (finite low 1))) = true := by
  let t := lo.num / (lo.den-lo.num)
  show (decide (t ≤ last) || above (mulR lo (finite t 1))) = true
  rcases le_or_gt t last with H | H
  · simp [H]
  · rw [Bool.or_eq_true]
    right
    change decide (lo.den * ((t-1)*t^1) ≤ lo.num * (t^(1+1)-1)) = true
    apply decide_eq_true
    have hdiff : (lo.den-lo.num)*t ≤ lo.num := Nat.mul_div_le _ _
    have h1 : lo.den*t ≤ lo.num*(t+1) := by
      rw [← Nat.sub_add_cancel h.le, Nat.add_mul, Nat.mul_add]
      omega
    have ht : 1≤t := by omega
    have p : t^(1+1)-1 = (t-1)*(t+1) := by
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ht
      rw [hr]
      simp
      ring_nf
      omega
    rw [p,pow_one]
    calc
      _ = (t-1)*(lo.den*t) := by ring
      _ ≤ (t-1)*(lo.num*(t+1)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring

private theorem upper_one_auto {hi : Ratio} (h : hi.num < hi.den) :
    let cap := max 2 (1*hi.den/(hi.den-hi.num))
    below (mulR hi (powR (up (cap+1)) 1)) = true := by
  let c := max 2 (hi.den/(hi.den-hi.num))
  dsimp only
  rw [one_mul]
  change decide (hi.num*(c+1)^1 ≤ hi.den*(c+1-1)^1) = true
  apply decide_eq_true
  have hd : 0 < hi.den-hi.num := by omega
  have hdiv : (hi.num/(hi.den-hi.num)+1) ≤ c := by
    unfold c
    apply le_trans _ (le_max_right _ _)
    apply le_of_eq
    calc
      _ = (hi.num+(hi.den-hi.num))/(hi.den-hi.num) := (Nat.add_div_right _ hd).symm
      _ = hi.den/(hi.den-hi.num) := by rw [Nat.add_sub_of_le h.le]
  have hlt := Nat.lt_mul_div_succ hi.num hd
  have hle : hi.num ≤ (hi.den-hi.num)*c := le_trans hlt.le (Nat.mul_le_mul_left _ hdiv)
  simp only [pow_one,Nat.add_sub_cancel]
  rw [Nat.mul_add,← Nat.sub_add_cancel h.le,Nat.add_mul]
  omega

private theorem empty_candidates {l c : ℕ} (hh : c < 6*((l+1)/6)+5) : candidates l c = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p h
  obtain ⟨hm,hc⟩ := List.mem_filter.mp h
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
  have hp : l<p ∧ p≤c := by
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    exact ⟨hc.1.1.1.1,hc.1.1.1.2⟩
  omega

/-- Avoid building an empty list or checking redundant ratio inequalities when
the last interval contains no integer congruent to five modulo six. -/
@[expose] def lastSlotCheck (pick : ℕ → List (Ratio × Ratio)) (keep : List ℕ → Bool) :
    ℕ → ℕ → Ratio → Ratio → List ℕ → Bool
  | 0, _, lo, hi, rev => above lo || below hi || keep rev.reverse
  | k+1, last, lo, hi, rev =>
    if above lo then true else if above hi then false else
    let l := lo.num/(lo.den-lo.num)
    let cap := max 2 ((k+1)*hi.den/(hi.den-hi.num))
    let floor := max l last
    if k=0 ∧ cap < 6*((floor+1)/6)+5 then true else
    (l ≤ last || above (mulR lo (finite l 1))) &&
      below (mulR hi (powR (up (cap+1)) (k+1))) &&
      (candidates floor cap).all fun p =>
        (pick p).all fun z => lastSlotCheck pick keep k p (mulR lo z.1) (mulR hi z.2) (p::rev)

theorem lastSlotCheck_eq (pick : ℕ → List (Ratio × Ratio)) (keep : List ℕ → Bool)
    (k last : ℕ) (lo hi : Ratio) (rev : List ℕ) :
    lastSlotCheck pick keep k last lo hi rev = partialIndexCheck pick keep k last lo hi rev := by
  induction k generalizing last lo hi rev with
  | zero => rfl
  | succ k ih =>
    rw [lastSlotCheck,partialIndexCheck]
    by_cases hl : above lo
    · simp only [hl,↓reduceIte]
    by_cases hh : above hi
    · simp only [hl,hh,Bool.false_eq_true,↓reduceIte]
    simp only [hl,hh,Bool.false_eq_true,↓reduceIte,ih]
    split
    · rename_i hs
      obtain ⟨rfl,hcap⟩ := hs
      have hl' : lo.num<lo.den := by simpa [above] using hl
      have hh' : hi.num<hi.den := by simpa [above] using hh
      rw [lower_auto hl',upper_one_auto hh',empty_candidates hcap]
      rfl
    · rfl

end OddPerfect.FiveThirds.IntervalCheck
