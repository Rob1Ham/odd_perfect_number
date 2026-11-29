module

public import OddPerfect.FiveThirdsFourSlotGrid
public import OddPerfect.FiveThirdsLength53Intervals
import all OddPerfect.FiveThirdsLength53Intervals
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Search over the remaining prime powers on a fixed integer grid

BRANCH_MAP: A1.
Closure: Eliminate every two-residue 65/61 cofactor of support at most eight
with three primes above 10^17 by certifying all four remaining prime powers.
-/

public section
namespace OddPerfect.FiveThirds.FourSlotSearch
open FourSlotGrid Length53Intervals

/-- Product of the primes from 5 through 53. -/
abbrev W : ℕ := 5431526412865007455

@[expose] def sieve (p : ℕ) : Bool :=
  (decide (p ≤ 53) && decide p.Prime) || (p.gcd W == 1)

/-- Enumerate a closed interval in the residue class 5 modulo 6. -/
@[expose] def progression (a b : ℕ) : List ℕ :=
  let start := a + (11-a%6)%6
  (List.range ((b+6-start)/6)).map (fun k => start+6*k)

@[expose] def candidates (r first lo hi : ℕ) : List ℕ :=
  let a := max first (up (61*lo) (65*D-61*lo))
  let b := r*65*D/(65*D-61*hi)
  (progression a b).filter sieve

@[expose] def rowCheck (go : ℕ → ℕ → ℕ → Bool) (lo hi p : ℕ) : Bool :=
  (bounds p).all (fun z => go (p+1) (times lo z.1) (hiTimes hi z.2))

/-- Exactly r primes remain. The numerical bounds are integers in units of
1/D and the next prime is at least first. -/
@[expose] def iCheck : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, lo, hi => decide (65*D < 61*lo ∨ 61*hi < 65*D)
  | r+1, first, lo, hi =>
    if 65*D < 61*lo then true
    else if 65*D ≤ 61*hi then false
    else (candidates (r+1) first lo hi).all (rowCheck (iCheck r) lo hi)

private theorem sieve_prime {p : ℕ} (hp : p.Prime) : sieve p = true := by
  by_cases div : p ∣ W
  · let s : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47,53}
    have wheel : W = s.prod id := by decide +kernel
    obtain ⟨q,hq,hpq⟩ := hp.prime.exists_mem_finset_dvd (wheel ▸ div)
    have hq' : 0 < q ∧ q ≤ 53 := by
      simp only [s,Finset.mem_insert,Finset.mem_singleton] at hq
      omega
    have small := (Nat.le_of_dvd hq'.1 (show p ∣ q from hpq)).trans hq'.2
    simp [sieve,small,hp]
  · have cop : p.gcd W = 1 := hp.coprime_iff_not_dvd.mpr div
    simp [sieve,cop]

private theorem mem_progression {p a b : ℕ} (hl : a ≤ p) (hu : p ≤ b) (mod : p%6=5) :
    p ∈ progression a b := by
  let start := a + (11-a%6)%6
  change p ∈ (List.range ((b+6-start)/6)).map _
  apply List.mem_map.mpr
  refine ⟨(p-start)/6,List.mem_range.mpr ?_,?_⟩ <;> dsimp [start] <;> omega

private theorem val_lt_target {n : ℕ} (h : 61*n < 65*D) : val n < T := by
  unfold val
  apply (div_lt_div_iff₀ (by norm_num [D]) (by decide : (0:ℚ)<61)).mpr
  exact_mod_cast (by simpa only [Nat.mul_comm n 61] using h : n*61 < 65*D)

private theorem target_lt_val {n : ℕ} (h : 65*D < 61*n) : T < val n := by
  unfold val
  apply (div_lt_div_iff₀ (by decide : (0:ℚ)<61) (by norm_num [D])).mpr
  exact_mod_cast (by simpa only [Nat.mul_comm n 61] using h : 65*D < n*61)

private theorem scale_den : (0:ℚ) < D := by norm_num [D]

/-- The first two reciprocal powers provide the lower endpoint for the least base. -/
private theorem lower_endpoint {p e lo : ℕ} (hp : 1<p) (he : 1≤e)
    (low : val lo * I p e ≤ T) (below : 61*lo < 65*D) :
    up (61*lo) (65*D-61*lo) ≤ p := by
  have first : 1 + (p:ℚ)⁻¹ ≤ I p e := by
    simpa [componentAbundancy, Finset.sum_range_succ] using
      ((componentAbundancy_strictMono hp.le).monotone he)
  have step := (mul_le_mul_of_nonneg_left first (val_nonneg lo)).trans low
  change (lo:ℚ)/D * (1+(p:ℚ)⁻¹) ≤ 65/61 at step
  have pos : (0:ℚ) < p := by exact_mod_cast (show 0<p by omega)
  field_simp [ne_of_gt pos,ne_of_gt scale_den] at step
  apply (up_le_iff (Nat.sub_pos_of_lt below)).mpr
  have hcast : ((61*lo : ℕ):ℚ) ≤ ((65*D-61*lo : ℕ):ℚ)*p := by
    rw [Nat.cast_sub below.le]
    push_cast
    norm_num [D] at step ⊢
    nlinarith only [step]
  exact_mod_cast hcast

/-- Bernoulli bounds all remaining factors without needing to evaluate a
power at the upper endpoint in each individual branch. -/
private theorem upper_endpoint {hi p r : ℕ} (hp : 1 < p) (below : 61*hi < 65*D)
    (upper : T ≤ val hi * H p ^ r) : p ≤ r*65*D/(65*D-61*hi) := by
  let f : ℚ := ((p:ℚ)-1)/p
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have ppos : (0:ℚ) < p := by linarith
  have fn : 0 ≤ f := div_nonneg (by linarith) ppos.le
  have cancel : H p * f = 1 := by
    change (p:ℚ) / ((p-1:ℕ):ℚ) * (((p:ℚ)-1)/p) = 1
    rw [Nat.cast_sub hp.le, Nat.cast_one]
    field_simp [ne_of_gt ppos,ne_of_gt (sub_pos.mpr hp')]
  have bound : T * f^r ≤ val hi := calc
    _ ≤ (val hi * H p ^ r) * f ^ r := mul_le_mul_of_nonneg_right upper (pow_nonneg fn _)
    _ = val hi := by rw [mul_assoc, ← mul_pow, cancel, one_pow, mul_one]
  have bern := one_add_mul_sub_le_pow (show -1 ≤ f by linarith) r
  have step := (mul_le_mul_of_nonneg_left bern (by decide +kernel : 0 ≤ T)).trans bound
  change (65/61:ℚ)*(1+r*((((p:ℚ)-1)/p)-1)) ≤ (hi:ℚ)/D at step
  field_simp [ne_of_gt ppos,ne_of_gt scale_den] at step
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt below)).mpr
  have hcast : (p:ℚ)*((65*D-61*hi : ℕ):ℚ) ≤ ((r*65*D : ℕ):ℚ) := by
    rw [Nat.cast_sub below.le]
    push_cast
    norm_num [D] at step ⊢
    nlinarith only [step]
  exact_mod_cast hcast

/-- A checked state excludes every ordered list of actual component bases
and exponents in its closed product interval. -/
theorem iCheck_sound (e : ℕ → ℕ) {xs : List ℕ} {r first lo hi : ℕ}
    (sorted : xs.Pairwise (· < ·)) (start : ∀ p ∈ xs, first ≤ p)
    (good : ∀ p ∈ xs, p.Prime ∧ p%6=5 ∧ 4≤e p ∧ (e p%6=0 ∨ e p%6=4))
    (len : xs.length=r) (cert : iCheck r first lo hi = true)
    (lower : val lo * (xs.map (fun p => componentAbundancy p (e p))).prod ≤ (65/61:ℚ))
    (upper : (65/61:ℚ) ≤ val hi * (xs.map (fun p => componentAbundancy p (e p))).prod) : False := by
  change val lo * prodI e xs ≤ T at lower
  change T ≤ val hi * prodI e xs at upper
  induction r generalizing xs first lo hi with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp len
    subst xs
    simp only [prodI,List.map_nil,List.prod_nil,mul_one] at lower upper
    rcases (of_decide_eq_true cert) with low | high
    · exact (target_lt_val low).not_ge lower
    · exact (val_lt_target high).not_ge upper
  | succ r ih =>
    cases xs with
    | nil => simp at len
    | cons p tail =>
      have sorted' := List.pairwise_cons.mp sorted
      obtain ⟨prime,residue,height,mod⟩ := good p List.mem_cons_self
      have tail_one := prod_one_le e tail
      have p_one := one_le_componentAbundancy p (e p)
      have ltlo : 61*lo < 65*D := by
        by_contra! large
        have eqimpossible : 61*lo ≠ 65*D := fun eq =>
          (by decide +kernel : ¬61 ∣ 65*D) (eq ▸ dvd_mul_right 61 lo)
        have gt := target_lt_val (show 65*D < 61*lo by omega)
        exact gt.not_ge ((le_mul_of_one_le_right (val_nonneg lo) (prod_one_le e (p::tail))).trans lower)
      have lthi : 61*hi < 65*D := by
        by_contra! large
        simp [iCheck,not_lt.mpr ltlo.le,large] at cert
      have rows : (candidates (r+1) first lo hi).all (rowCheck (iCheck r) lo hi) = true := by
        simpa only [iCheck,ite_eq_right (not_lt.mpr ltlo.le),ite_eq_right (not_le.mpr lthi)] using cert
      have head_lower : val lo * I p (e p) ≤ T := by
        rw [show prodI e (p::tail) = I p (e p)*prodI e tail from rfl, ← mul_assoc] at lower
        exact (le_mul_of_one_le_right (mul_nonneg (val_nonneg lo) (zero_le_one.trans p_one)) tail_one).trans lower
      have head_upper : T ≤ val hi * H p ^ (r+1) := upper.trans (mul_le_mul_of_nonneg_left
        (prod_cap prime.one_lt (fun q hq => by
          rcases List.mem_cons.mp hq with rfl|m
          · rfl
          · exact (sorted'.1 q m).le) len.le) (val_nonneg hi))
      have member : p ∈ candidates (r+1) first lo hi :=
        List.mem_filter.mpr ⟨mem_progression (max_le (start p List.mem_cons_self)
          (lower_endpoint prime.one_lt (by omega) head_lower ltlo))
          (upper_endpoint prime.one_lt lthi head_upper) residue,sieve_prime prime⟩
      obtain ⟨z,hz,left,right⟩ := bounds_cover prime.one_lt height mod
      have branch := List.all_eq_true.mp (List.all_eq_true.mp rows p member) z hz
      have tail_positive := zero_le_one.trans tail_one
      have hlow := (times_le lo z.1).trans (mul_le_mul_of_nonneg_left left (val_nonneg lo))
      have hhigh := (mul_le_mul_of_nonneg_left right (val_nonneg hi)).trans (le_hiTimes hi z.2)
      refine ih sorted'.2 (fun q hq => sorted'.1 q hq) (fun q hq => good q (List.mem_cons_of_mem _ hq))
        (by simpa only [List.length_cons,Nat.succ.injEq] using len) branch ?_ ?_
      · exact (mul_le_mul_of_nonneg_right hlow tail_positive).trans (by simpa only [prodI,
          List.map_cons,List.prod_cons,mul_assoc] using lower)
      · exact (by simpa only [prodI,List.map_cons,List.prod_cons,mul_assoc] using upper :
          T ≤ val hi * I p (e p) * prodI e tail).trans (mul_le_mul_of_nonneg_right hhigh tail_positive)

end OddPerfect.FiveThirds.FourSlotSearch
