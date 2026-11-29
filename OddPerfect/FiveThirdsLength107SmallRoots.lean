module

public import OddPerfect.FiveThirdsLength107
import OddPerfect.FiveThirdsFiftyTwoPrime
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Primality.Lucas

/-!
# Small prime bases returning the prime at length 107

BRANCH_MAP: A1. Closure: every prime up to ten to the seventeenth that can
return the length-107 prime under the cofactor height bound is 61. This
leaves the single large supplier responsible for all remaining copies.
-/

public section
namespace OddPerfect.FiveThirds
open Mathlib.Tactic.Primality

private abbrev Q := length107Output
private abbrev smallBound : ℕ := 10^17

private def fits (r : ℕ) : Bool := decide (smallBound < r ∨ 61 ∣ r)

private def scanRoots (g : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, r => fits r && scanRoots g n (r*g%Q)

private theorem scanRoots_sound {g n a j : ℕ}
    (checked : scanRoots g n (g^a % Q) = true) (hj : j < n) :
    fits (g^(a+j) % Q) = true := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    rw [scanRoots, Bool.and_eq_true] at checked
    cases j with
    | zero => simpa using checked.1
    | succ j =>
      have rest := checked.2
      rw [Nat.mod_mul_mod, ← pow_succ] at rest
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using ih rest (by omega : j < n)

private def rootBlocks (g d : ℕ) : Bool :=
  (List.range ((d+127)/128)).all fun k =>
    scanRoots g (min 128 (d-(128*k+1))) (powMod g (128*k+1) Q)

private theorem rootBlocks_sound {g d i : ℕ} (checked : rootBlocks g d = true)
    (hi : 0 < i) (hlt : i < d) : smallBound < g^i % Q ∨ 61 ∣ g^i % Q := by
  let k := (i-1)/128
  let j := (i-1)%128
  have hj : j < 128 := Nat.mod_lt _ (by decide)
  have hi' : 128*k+1+j = i := by
    have := Nat.div_add_mod (i-1) 128
    dsimp [k,j]
    omega
  have hk : k < (d+127)/128 := by omega
  have h := List.all_eq_true.mp checked k (List.mem_range.mpr hk)
  change scanRoots g (min 128 (d-(128*k+1))) (powMod g (128*k+1) Q) = true at h
  rw [powMod_def] at h
  have h' := scanRoots_sound h (lt_min hj (by omega : j < d-(128*k+1)))
  simpa only [hi', fits, decide_eq_true_eq] using h'

private theorem root_prime_eq {s d g : ℕ} (prime : s.Prime) (small : s ≤ smallBound)
    (hd : 0 < d) (period : powMod g d Q = 1) (checked : rootBlocks g d = true)
    (kill : (s : ZMod Q)^d = 1) : s = 61 := by
  let : Fact Q.Prime := ⟨length_one_hundred_seven_output_prime⟩
  let : NeZero d := ⟨hd.ne'⟩
  have gpow : (g : ZMod Q)^d = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod _ Q, ← powMod_def, period, Nat.cast_one]
  have gorder : orderOf (g : ZMod Q) = d := by
    have pos := (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, gpow⟩).orderOf_pos
    have upper := orderOf_le_of_pow_eq_one hd gpow
    by_contra! ne
    have gap := rootBlocks_sound checked pos (by omega)
    have val := congrArg ZMod.val (pow_orderOf_eq_one (x := (g : ZMod Q)))
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one'' (by decide)] at val
    rw [val] at gap
    exact (by decide : ¬(smallBound < 1 ∨ 61 ∣ 1)) gap
  obtain ⟨i, hi, heq⟩ := (IsPrimitiveRoot.iff_orderOf.mpr gorder).eq_pow_of_pow_eq_one kill
  have same := congrArg ZMod.val heq
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (small.trans_lt (by decide : smallBound < Q))] at same
  have big := prime.one_lt
  cases i with
  | zero => simp only [pow_zero, Nat.mod_eq_of_lt (by decide : 1 < Q)] at same; omega
  | succ i =>
    have gap := rootBlocks_sound checked (Nat.succ_pos i) hi
    rw [same] at gap
    exact ((Nat.dvd_prime prime).mp (gap.resolve_left (Nat.not_lt_of_ge small))).resolve_left
      (by decide) |>.symm

private def shortOrder (m : ℕ) : Prop :=
  m = 31 ∨ m = 61 ∨ m = 107 ∨ m = 1891 ∨ m = 2333 ∨ m = 3317 ∨ m = 6527

private instance (m : ℕ) : Decidable (shortOrder m) := by unfold shortOrder; infer_instance

private def orderTest (n : ℕ) : Bool :=
  decide (1 < n → n ∣ Q-1 → n.Coprime 6 → shortOrder n)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem shortOrder_table :
    (List.range 513).all (fun k => (List.range 128).all (fun j => orderTest (128*k+j))) = true := by
  decide +kernel

private theorem shortOrder_of_dvd {m : ℕ} (hm : 1 < m) (divides : m ∣ Q-1)
    (cop : m.Coprime 6) (bound : m ≤ 65536) : shortOrder m := by
  have row := List.all_eq_true.mp shortOrder_table (m/128) (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp row (m%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change orderTest (128*(m/128)+m%128) = true at cell
  rw [Nat.div_add_mod] at cell
  exact (of_decide_eq_true cell) hm divides cop

/-- The only admissible nonidentity orders at most 734 are 31, 61 and 107. -/
theorem length107_return_order_le_734 {m : ℕ} (hm : 1 < m) (divides : m ∣ length107Output-1)
    (cop : m.Coprime 6) (bound : m ≤ 734) : m = 31 ∨ m = 61 ∨ m = 107 := by
  have := shortOrder_of_dvd hm divides cop (by omega)
  unfold shortOrder at this
  omega

private abbrev quotient := (Q-1)/largeLength53Factor

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem tinyBase_table : ∀ s : Fin 62, s.val.Prime → s.val ≠ 61 →
    powMod s.val quotient Q ≠ 1 := by decide +kernel

private theorem tiny_base_eq {s m : ℕ} (prime : s.Prime) (bound : s < 62) (hm : 1 < m)
    (divides : m ∣ Q-1) (cap : m ≤ 393216) (kill : (s : ZMod Q)^m = 1) : s = 61 := by
  by_contra neq
  have cop : m.Coprime largeLength53Factor := by
    apply Nat.Coprime.symm
    apply fifty_two_large_output_prime.coprime_iff_not_dvd.mpr
    intro dvd
    have le := Nat.le_of_dvd (by omega : 0 < m) dvd
    have : 393216 < largeLength53Factor := by decide
    omega
  have fac : Q-1 = largeLength53Factor * quotient := by decide +kernel
  rw [fac] at divides
  have qu := cop.dvd_of_dvd_mul_left divides
  have eq := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one kill).trans qu)
  have value := congrArg ZMod.val eq
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one'' (by decide), ← powMod_def] at value
  exact tinyBase_table ⟨s,bound⟩ prime neq value

private abbrev smallGenerator1891 : ℕ := 1703760865404903910183867086243507154156838968314668282813323287443105377828162105017304094861561166434538020745589969394062718920978264076764636484022971529337640016509882767332627337474940

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem smallRoots1891 {s : ℕ} (hp : s.Prime) (small : s ≤ smallBound)
    (kill : (s : ZMod Q)^1891 = 1) : s = 61 :=
  root_prime_eq (g := smallGenerator1891) hp small (by decide)
    (by decide +kernel) (by decide +kernel) kill

private abbrev smallGenerator2333 : ℕ := 1376780872005143619139017677159636345613700333896967629363748643472480130204262392520180673839558876617178447353199292462039704493852498693163610855500859728732979305255687894576052162384438

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem smallRoots2333 {s : ℕ} (hp : s.Prime) (small : s ≤ smallBound)
    (kill : (s : ZMod Q)^2333 = 1) : s = 61 :=
  root_prime_eq (g := smallGenerator2333) hp small (by decide)
    (by decide +kernel) (by decide +kernel) kill

private abbrev smallGenerator3317 : ℕ := 1465054027054458050460693165582607575691819999501220588375230150579930604570161373950926790173043485542332925362649607177462332321276964339790009713593814622146916100301887685079734184414311

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem smallRoots3317 {s : ℕ} (hp : s.Prime) (small : s ≤ smallBound)
    (kill : (s : ZMod Q)^3317 = 1) : s = 61 :=
  root_prime_eq (g := smallGenerator3317) hp small (by decide)
    (by decide +kernel) (by decide +kernel) kill

private abbrev smallGenerator6527 : ℕ := 1561883954015158784746909908981834018203321287074305769343698940101375585462178786709144519888479325906935355105478629211257243131980839012202726851860510262557771163452983020042534492274233

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem smallRoots6527 {s : ℕ} (hp : s.Prime) (small : s ≤ smallBound)
    (kill : (s : ZMod Q)^6527 = 1) : s = 61 :=
  root_prime_eq (g := smallGenerator6527) hp small (by decide)
    (by decide +kernel) (by decide +kernel) kill

/-- Among small primes whose exponent permits a return of the length-107
prime, only 61 can do so under the component height bounds. -/
theorem length107_small_return_base_eq_sixty_one {s m : ℕ} (prime : s.Prime)
    (small : s ≤ 10^17) (nontrivial : 1 < m) (divides : m ∣ length107Output-1)
    (cop : m.Coprime 6) (cap : m ≤ 393216) (joint : 62 ≤ s → m ≤ 65536)
    (root : length107Output ∣ s^m-1) : s = 61 := by
  have kill : (s : ZMod Q)^m = 1 := by
    have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ prime.pos)).mpr root
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ Q).mpr hd.symm
  by_cases tiny : s < 62
  · exact tiny_base_eq prime tiny nontrivial divides cap kill
  have ord := orderOf_dvd_of_pow_eq_one kill
  have enlarge (d : ℕ) (h : m ∣ d) : (s : ZMod Q)^d = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (ord.trans h)
  rcases shortOrder_of_dvd nontrivial divides cop (joint (by omega)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact smallRoots1891 prime small (enlarge _ (by decide))
  · exact smallRoots1891 prime small (enlarge _ (by decide))
  · exact smallRoots3317 prime small (enlarge _ (by decide))
  · exact smallRoots1891 prime small kill
  · exact smallRoots2333 prime small kill
  · exact smallRoots3317 prime small kill
  · exact smallRoots6527 prime small kill

end OddPerfect.FiveThirds
