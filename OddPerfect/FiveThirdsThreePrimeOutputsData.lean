module

public import OddPerfect.FiveThirdsFourSlotSearch
import all OddPerfect.FiveThirdsSmallRowCover
public import Mathlib.Tactic.Primality.Lucas

/-!
# Fifteen exponent lengths with three compulsory prime outputs

BRANCH_MAP: A1. Each triple consists of distinct primes dividing the
geometric sum at 61. At most three further bases fit beside these primes,
61 and a prime above 10^32. Outward rounding includes all finite exponents
and all primes in those three remaining positions.
-/

public section
namespace OddPerfect.FiveThirds.ThreePrimeOutputs

open Mathlib.Tactic.Primality FourSlotGrid FourSlotSearch

structure Row where
  length : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Repr

@[expose] def Row.outputs (r : Row) := [r.a,r.b,r.c]

@[expose] def rows : List Row := [
  ⟨239,479,1913,16253⟩, ⟨977,13679,728843,7745657⟩, ⟨1409,2819,28181,1879607⟩,
  ⟨1889,3779,37781,309797⟩, ⟨3323,1182989,2239703,8081537⟩, ⟨3779,7559,120929,34766801⟩,
  ⟨3821,76421,99347,499175441⟩, ⟨10193,6380819,198783887,334065383⟩, ⟨11369,22739,206233661,321719963⟩,
  ⟨12263,24527,245261,806439407⟩, ⟨12329,24659,394529,27099143⟩, ⟨13049,26099,104393,574157⟩,
  ⟨14969,3353057,119752001,883620071⟩, ⟨15053,481697,1836467,45640697⟩, ⟨21179,42359,423581,105640853⟩]

set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

private def smallProduct : ℕ := 165938134035564983533755533521509700328806018483

private theorem small_divisors :
    (List.range 2).all (FiniteThreeHigh.noDivisorBlock smallProduct) = true := by decide +kernel

private theorem small_prime {q : ℕ} (lo : 1 < q) (hi : q ≤ 178^2) (d : q ∣ smallProduct) :
    q.Prime := by
  apply FiniteThreeHigh.prime_from_product lo hi d
  intro p pos bound
  have hb := List.all_eq_true.mp small_divisors ((p-2)/100) (List.mem_range.mpr (by omega))
  exact FiniteThreeHigh.block_not_dvd hb (by omega) (by omega)

private def largeProduct : ℕ := 4099841262076119944243257412943073988787123458552696577499969290623082047864295100729181423805775843640471381634576766096620960165790918709889775032002131481657202582375584069547106896638745702753074291878025726900907983

private theorem large_divisors :
    (List.range 317).all (FiniteThreeHigh.noDivisorBlock largeProduct) = true := by decide +kernel

private theorem large_prime {q : ℕ} (lo : 1 < q) (hi : q ≤ 31623^2) (d : q ∣ largeProduct) :
    q.Prime := by
  apply FiniteThreeHigh.prime_from_product lo hi d
  intro p pos bound
  have hb := List.all_eq_true.mp large_divisors ((p-2)/100) (List.mem_range.mpr (by omega))
  exact FiniteThreeHigh.block_not_dvd hb (by omega) (by omega)

private def primeCheck (q : ℕ) : Bool :=
  if q ≤ 31623 then decide (1 < q ∧ q ≤ 178^2 ∧ q ∣ smallProduct)
  else decide (1 < q ∧ q ≤ 31623^2 ∧ q ∣ largeProduct)

private theorem certified_prime {q : ℕ} (h : primeCheck q = true) : q.Prime := by
  unfold primeCheck at h
  split at h
  · obtain ⟨lo,hi,dvd⟩ := of_decide_eq_true h
    exact small_prime lo hi dvd
  · obtain ⟨lo,hi,dvd⟩ := of_decide_eq_true h
    exact large_prime lo hi dvd

theorem row_bounds {r : Row} (h : r ∈ rows) :
    190 < r.length ∧ 61 < r.a ∧ r.a < r.b ∧ r.b < r.c ∧ r.c < 10^32 := by
  have checked : rows.all (fun r => decide
      (190 < r.length ∧ 61 < r.a ∧ r.a < r.b ∧ r.b < r.c ∧ r.c < 10^32)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r h)

theorem row_output {r : Row} (h : r ∈ rows) {q : ℕ} (hq : q ∈ r.outputs) :
    q.Prime ∧ 65 < q ∧ q.Coprime 65 ∧ powMod 61 r.length q = 1 := by
  have checked : rows.all (fun r => r.outputs.all (fun q => primeCheck q &&
      decide (65 < q ∧ q.Coprime 65 ∧ powMod 61 r.length q = 1))) = true := by decide +kernel
  have info := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checked r h) q hq)
  exact ⟨certified_prime info.1,of_decide_eq_true info.2⟩

@[expose] def lower (r : Row) :=
  times (times (times (lowH 61 190) (lowH r.a 4)) (lowH r.b 4)) (lowH r.c 4)

@[expose] def upper (r : Row) :=
  hiTimes (hiTimes (hiTimes (hiTimes (lim 61) (lim r.a)) (lim r.b)) (lim r.c)) (lim (10^32))

/-- All ordered completions with up to three free primes miss 65/61,
including exponents above the last finite bin. -/
theorem grid {r : Row} (h : r ∈ rows) {k : ℕ} (hk : k ≤ 3) :
    iCheck k 5 (lower r) (upper r) = true := by
  have checked : rows.all (fun r => (List.range 4).all (fun k => iCheck k 5 (lower r) (upper r))) = true := by
    decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp checked r h) k (List.mem_range.mpr (by omega))

end OddPerfect.FiveThirds.ThreePrimeOutputs
