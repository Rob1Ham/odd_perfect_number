module

public import OddPerfect.FiveThirdsFourSmallRankCheck
import all OddPerfect.FiveThirdsFourSlotSearch
import all OddPerfect.FiveThirdsLength53Intervals

/-!
# Soundness of the four-small-prime calculation

BRANCH_MAP: A1. Closure: the finite rectangle and exponent checks provide
an upper bound for the first four actual prime bases of a sorted support.
-/

public section
namespace OddPerfect.FiveThirds.FourSmallRank
open FourSlotGrid FourSlotSearch Length53Intervals

private structure Frame (e : ℕ → ℕ) (xs : List ℕ) (first lo hi : ℕ) : Prop where
  sorted : xs.Pairwise (· < ·)
  first_le : ∀ p ∈ xs, first ≤ p
  good : ∀ p ∈ xs, p.Prime ∧ p%6=5 ∧ 4≤e p ∧ (e p%6=0 ∨ e p%6=4)
  lower : val lo * prodI e xs ≤ T
  upper : T ≤ val hi * prodI e xs

private theorem below_of_le {a : ℕ} (h : val a ≤ T) : 61*a < 65*D := by
  by_contra! large
  have ne : 61*a ≠ 65*D := fun eq =>
    (by decide +kernel : ¬61 ∣ 65*D) (eq ▸ dvd_mul_right 61 a)
  exact (target_lt_val (show 65*D < 61*a by omega)).not_ge h

private theorem Frame.open_bracket {e xs first lo hi} (f : Frame e xs first lo hi) {rows : Bool}
    (ok : bracket lo hi rows = true) : 61*lo<65*D ∧ 61*hi<65*D ∧ rows = true := by
  have L := below_of_le ((le_mul_of_one_le_right (val_nonneg lo) (prod_one_le e xs)).trans f.lower)
  simp only [bracket,ite_eq_right (not_lt.mpr L.le)] at ok
  split at ok
  · contradiction
  · exact ⟨L,by omega,ok⟩

private theorem Frame.head_lower {e p xs first lo hi} (f : Frame e (p::xs) first lo hi) :
    val lo * I p (e p) ≤ T := by
  have l := f.lower
  change val lo * (I p (e p)*prodI e xs) ≤ T at l
  rw [← mul_assoc] at l
  exact (le_mul_of_one_le_right (mul_nonneg (val_nonneg _) (zero_le_one.trans
    (one_le_componentAbundancy ..))) (prod_one_le e xs)).trans l

private theorem Frame.endpoints {e p xs first lo hi r} (f : Frame e (p::xs) first lo hi)
    (len : (p::xs).length ≤ r) (low : 61*lo<65*D) (high : 61*hi<65*D) :
    firstBound first lo ≤ p ∧ p ≤ nextCap r hi := by
  obtain ⟨pr,_,exp,_⟩ := f.good p List.mem_cons_self
  have up := f.upper.trans (mul_le_mul_of_nonneg_left
    (prod_cap pr.one_lt (fun q hq => by
      rcases List.mem_cons.mp hq with rfl|m
      · rfl
      · exact ((List.pairwise_cons.mp f.sorted).1 q m).le) len) (val_nonneg hi))
  exact ⟨max_le (f.first_le _ List.mem_cons_self) (lower_endpoint pr.one_lt (by omega) f.head_lower low),
    upper_endpoint pr.one_lt high up⟩

private theorem Frame.descend {e p xs first lo hi} (f : Frame e (p::xs) first lo hi)
    {z : ℕ × ℕ} (lz : val z.1 ≤ I p (e p)) (uz : I p (e p) ≤ val z.2) :
    Frame e xs (p+1) (times lo z.1) (hiTimes hi z.2) := by
  have tail := List.pairwise_cons.mp f.sorted
  refine ⟨tail.2,tail.1,fun q hq => f.good q (List.mem_cons_of_mem _ hq),?_,?_⟩
  · have l := (times_le lo z.1).trans (mul_le_mul_of_nonneg_left lz (val_nonneg _))
    exact (mul_le_mul_of_nonneg_right l (zero_le_one.trans (prod_one_le e xs))).trans
      (by simpa only [prodI,List.map_cons,List.prod_cons,mul_assoc] using f.lower)
  · have u := (mul_le_mul_of_nonneg_left uz (val_nonneg hi)).trans (le_hiTimes hi z.2)
    exact (by simpa only [prodI,List.map_cons,List.prod_cons,mul_assoc] using f.upper :
      T ≤ val hi * I p (e p) * prodI e xs).trans
      (mul_le_mul_of_nonneg_right u (zero_le_one.trans (prod_one_le e xs)))

private theorem Frame.head_usable {e p xs first lo hi} (f : Frame e (p::xs) first lo hi) :
    usable lo p = true := by
  obtain ⟨pr,mod,ht,_⟩ := f.good p List.mem_cons_self
  have lowerH := (lowH_le pr.one_lt 4).trans ((componentAbundancy_strictMono pr.pos).monotone ht)
  have l := (times_le lo (lowH p 4)).trans (mul_le_mul_of_nonneg_left lowerH (val_nonneg _))
  simp [usable,mod,sieve_prime pr,below_of_le (l.trans f.head_lower)]

private theorem advance_le {lo p a : ℕ} (fuel : ℕ) (ha : a ≤ p) (ok : usable lo p = true) :
    advance lo fuel a ≤ p := by
  induction fuel generalizing a with
  | zero => exact ha
  | succ fuel ih =>
    rw [advance]
    split
    · exact ha
    · apply ih
      by_contra! ge
      obtain rfl : a = p := by omega
      contradiction

/-- The bound at any lower endpoint of the interval for the third base
is a valid bound on the next prime in the actual list. -/
private theorem Frame.following_cap {e p y xs first lo hi l r} (f : Frame e (p::y::xs) first lo hi)
    (len : (y::xs).length ≤ r) (base : 1<l) (hl : l ≤ p)
    (below : 61*hiTimes hi (lim l) < 65*D) : y ≤ nextCap r (hiTimes hi (lim l)) := by
  have sorted := (List.pairwise_cons.mp f.sorted).2
  have prime := (f.good y (by simp)).1
  have bound := (upper_base base hl (e p)).trans (limit_le_lim base)
  have upHead := (mul_le_mul_of_nonneg_left bound (val_nonneg hi)).trans (le_hiTimes hi (lim l))
  have up : T ≤ val (hiTimes hi (lim l)) * prodI e (y::xs) := by
    exact (by simpa only [prodI,List.map_cons,List.prod_cons,mul_assoc] using f.upper :
      T ≤ val hi * I p (e p) * prodI e (y::xs)).trans
      (mul_le_mul_of_nonneg_right upHead (zero_le_one.trans (prod_one_le e _)))
  apply upper_endpoint prime.one_lt below
  refine up.trans (mul_le_mul_of_nonneg_left (prod_cap prime.one_lt (fun q hq => ?_) len) (val_nonneg _))
  rcases List.mem_cons.mp hq with rfl|m
  · rfl
  · exact ((List.pairwise_cons.mp sorted).1 q m).le

private theorem rectangles_sound {C m r hi p y : ℕ} (fuel l h : ℕ)
    (ok : rectangles C m r hi fuel l h = true) (hl : l≤p) (hh : p≤h)
    (cap : ∀ a ≤ p, 1<a → 61*hiTimes hi (lim a)<65*D → y≤nextCap r (hiTimes hi (lim a))) :
    m*p*y≤C := by
  have direct (pass : 1<l ∧ 61*hiTimes hi (lim l)<65*D ∧ m*h*nextCap r (hiTimes hi (lim l))≤C) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left m hh) (cap l hl pass.1 pass.2.1)).trans pass.2.2
  induction fuel generalizing l h with
  | zero => exact direct (of_decide_eq_true ok)
  | succ f ih =>
    simp only [rectangles] at ok
    split at ok
    · exact direct (by assumption)
    · simp only [Bool.and_eq_true] at ok
      by_cases atLeft : p ≤ (l+h)/2
      · exact ih l ((l+h)/2) ok.1 hl atLeft (fun pass =>
          (Nat.mul_le_mul (Nat.mul_le_mul_left m atLeft) (cap l hl pass.1 pass.2.1)).trans pass.2.2)
      · exact ih ((l+h)/2+1) h ok.2 (by omega) hh (fun pass =>
          (Nat.mul_le_mul (Nat.mul_le_mul_left m hh) (cap _ (by omega) pass.1 pass.2.1)).trans pass.2.2)

private theorem rankCheck_sound {e : ℕ → ℕ} {C k : ℕ} (d : ℕ) {m first lo hi : ℕ} {xs : List ℕ}
    (f : Frame e xs first lo hi) (len : xs.length=d+k+2)
    (ok : rankCheck k C d m first lo hi = true) : m * (xs.take (d+2)).prod ≤ C := by
  induction d generalizing m first lo hi xs with
  | zero =>
    simp only [Nat.zero_add] at len
    obtain ⟨low,high,ok⟩ := f.open_bracket ok
    cases xs with
    | nil => simp only [List.length_nil] at len; omega
    | cons p tail =>
      cases tail with
      | nil => simp only [List.length_cons,List.length_nil] at len; omega
      | cons y tail =>
        obtain ⟨a,b⟩ := f.endpoints len.le low high
        have a' := advance_le 64 a f.head_usable
        simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
        rcases ok with no|checked
        · omega
        · have pay := rectangles_sound (C:=C) (m:=m) (r:=k+1) (hi:=hi) (p:=p) (y:=y) 17
            (advance lo 64 (firstBound first lo)) (nextCap (k+2) hi) checked a' b
            (fun x hx hpos hhigh => f.following_cap (by simp only [List.length_cons] at len ⊢; omega) hpos hx hhigh)
          simpa only [List.take_succ_cons,List.take_zero,List.prod_nil,List.prod_cons,
            Nat.mul_one,Nat.mul_assoc] using pay
  | succ d ih =>
    obtain ⟨low,high,rows⟩ := f.open_bracket ok
    cases xs with
    | nil => simp only [List.length_nil] at len; omega
    | cons p tail =>
      have room : (p::tail).length≤d+k+3 := by omega
      obtain ⟨a,b⟩ := f.endpoints room low high
      obtain ⟨pr,res,height,mod⟩ := f.good p List.mem_cons_self
      have member : p ∈ candidates (d+k+3) first lo hi := List.mem_filter.mpr
        ⟨mem_progression a b res,sieve_prime pr⟩
      obtain ⟨z,hz,lz,uz⟩ := rankBins_cover pr.one_lt height mod
      have row := List.all_eq_true.mp (List.all_eq_true.mp rows p member) z hz
      have pay := ih (f.descend lz uz) (by simp only [List.length_cons] at len; omega) row
      simpa only [List.take_succ_cons,List.prod_cons,Nat.mul_assoc] using pay

/-- Transfer an initial certificate to the first four members of an actual sorted support. -/
theorem of_checked {xs : List ℕ} (e : ℕ → ℕ) {C k : ℕ}
    (sorted : xs.Pairwise (· < ·))
    (good : ∀ p ∈ xs, p.Prime ∧ p%6=5 ∧ 4≤e p ∧ (e p%6=0 ∨ e p%6=4))
    (len : xs.length=k+4)
    (low : componentAbundancy 61 190 * (xs.map (fun p => componentAbundancy p (e p))).prod ≤ (65/61:ℚ))
    (high : (65/61:ℚ) ≤ primeAbundancyLimit 61 * primeAbundancyLimit (10^32) *
      (xs.map (fun p => componentAbundancy p (e p))).prod)
    (ok : rankCheck k C 2 1 5 startLower startUpper = true) : (xs.take 4).prod ≤ C := by
  have nn := zero_le_one.trans (prod_one_le e xs)
  have l := (mul_le_mul_of_nonneg_right (lowH_le (p:=61) (by decide) 190) nn).trans low
  have u : primeAbundancyLimit 61 * primeAbundancyLimit (10^32) ≤ val startUpper := by decide +kernel
  have frame : Frame e xs 5 startLower startUpper :=
    ⟨sorted,fun p hp => by have := (good p hp).2.1; omega,good,l,high.trans (mul_le_mul_of_nonneg_right u nn)⟩
  simpa only [Nat.one_mul] using rankCheck_sound 2 frame (by omega) ok

end OddPerfect.FiveThirds.FourSmallRank
