module

public import OddPerfect.FiveThirdsResidualSlotsRows
public import OddPerfect.FiveThirdsFourSlotSearch
import all OddPerfect.FiveThirdsSmallRowCover
public import Mathlib.Tactic.Primality.Lucas

/-!
# Arithmetic and three-slot interval certificates for residual outputs

BRANCH_MAP: A1. The named primes divide the geometric sum, while the
anonymous residual prime is known only to exceed the row cutoff. Its
component is bounded above by the limiting abundancy at that cutoff.
-/

public section
namespace OddPerfect.FiveThirds.ResidualSlots
open FourSlotGrid FourSlotSearch Mathlib.Tactic.Primality

set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

private def smallProduct : ℕ := 374782069280799646479860962447532567110778266513

private theorem small_divisors :
    (List.range 2).all (FiniteThreeHigh.noDivisorBlock smallProduct) = true := by decide +kernel

private theorem small_prime {q : ℕ} (lo : 1 < q) (hi : q ≤ 178^2) (d : q ∣ smallProduct) :
    q.Prime := by
  apply FiniteThreeHigh.prime_from_product lo hi d
  intro p pos bound
  have hb := List.all_eq_true.mp small_divisors ((p-2)/100) (List.mem_range.mpr (by omega))
  exact FiniteThreeHigh.block_not_dvd hb (by omega) (by omega)

private def largeProduct : ℕ := 237140366918714649523900181282355534173230079627757279019116937532377456256206741628565191026929011593275028369318569961272548469366749897153396765613536686400370092049186600360815305542007221970029935469854211361711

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

theorem row_bounds {r : Row} (h : r ∈ regularRows) :
    190 < r.length ∧ 61 < r.a ∧ r.a < r.b ∧ r.b < r.cutoff ∧ r.cutoff < 10^32 := by
  have checked : regularRows.all (fun r => decide
      (190 < r.length ∧ 61 < r.a ∧ r.a < r.b ∧ r.b < r.cutoff ∧ r.cutoff < 10^32)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r h)

theorem row_output {r : Row} (h : r ∈ regularRows) {q : ℕ} (hq : q ∈ [r.a,r.b]) :
    q.Prime ∧ 65 < q ∧ q.Coprime 65 ∧ powMod 61 r.length q = 1 := by
  have checked : regularRows.all (fun r => [r.a,r.b].all (fun q => primeCheck q &&
      decide (65 < q ∧ q.Coprime 65 ∧ powMod 61 r.length q = 1))) = true := by decide +kernel
  have info := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checked r h) q hq)
  exact ⟨certified_prime info.1,of_decide_eq_true info.2⟩

@[expose] def lower (r : Row) := times (times (lowH 61 190) (lowH r.a 4)) (lowH r.b 4)

@[expose] def upper (r : Row) :=
  hiTimes (hiTimes (hiTimes (hiTimes (lim 61) (lim r.a)) (lim r.b)) (lim r.cutoff)) (lim (10^32))

/-- Actual prime powers in up to three free positions cannot attain 65/61
between these endpoints. The last exponent intervals extend to infinity. -/
theorem grid {r : Row} (h : r ∈ regularRows) {k : ℕ} (hk : k ≤ 3) :
    iCheck k 5 (lower r) (upper r) = true := by
  have checked : regularRows.all (fun r =>
      (List.range 4).all (fun k => iCheck k 5 (lower r) (upper r))) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp checked r h) k (List.mem_range.mpr (by omega))

end OddPerfect.FiveThirds.ResidualSlots
