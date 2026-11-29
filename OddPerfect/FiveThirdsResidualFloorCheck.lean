module

public import Mathlib.Data.Nat.Prime.Basic

/-!
# A product certificate for all small potential residual prime divisors

BRANCH_MAP: A1. Multiplicative order places each possible residual prime
in an arithmetic progression. A balanced product and a single gcd certify
that an entire initial segment avoids the residual.
-/

public section
namespace OddPerfect.FiveThirds.ResidualFloor

/-- Product of the first 2^depth terms starting at a with difference d. -/
@[expose] def blockProduct (d a : Nat) : Nat → Nat
  | 0 => a
  | depth+1 => blockProduct d a depth * blockProduct d (a+d*2^depth) depth

/-- Product of the first n terms using its binary expansion. -/
@[expose] def initialTerms (d a : Nat) : Nat → Nat → Nat
  | 0, n => if n = 0 then 1 else a
  | depth+1, n =>
    let k := 2^depth
    if n < k then initialTerms d a depth n else blockProduct d a depth * initialTerms d (a+d*k) depth (n-k)
/-- Residual of the geometric sum after removing its two named factors. -/
@[expose] def residual (n a b : ℕ) : ℕ := (61^n-1)/(60*a*b)

/-- The product includes every positive integer greater than one that is
one modulo 2n through the inclusive cutoff. -/
@[expose] def floorCheck (n a b bound depth : Nat) : Bool :=
  let count := (bound-1)/(2*n)
  let R := residual n a b
  decide (count ≤ 2^depth ∧ Nat.gcd R (initialTerms (2*n) (2*n+1) depth count) = 1)

private theorem blockProduct_dvd {d a j t : Nat} (h : j < 2^t) : a+d*j ∣ blockProduct d a t := by
  induction t generalizing a j with
  | zero =>
    have hz : j=0 := by simpa using h
    simp [hz,blockProduct]
  | succ t ih =>
    change a+d*j ∣ blockProduct d a t * blockProduct d (a+d*2^t) t
    by_cases low : j < 2^t
    · exact dvd_mul_of_dvd_left (ih low) _
    · have width : j-2^t < 2^t := by rw [pow_succ] at h; omega
      have eq : a+d*2^t+d*(j-2^t) = a+d*j := by
        rw [Nat.add_assoc, ← Nat.mul_add]; congr 2; omega
      exact dvd_mul_of_dvd_right (eq ▸ ih (a := a+d*2^t) width) _

private theorem initialTerms_dvd {d a j n t : Nat} (h : j < n) (width : n ≤ 2^t) :
    a+d*j ∣ initialTerms d a t n := by
  induction t generalizing a j n with
  | zero =>
    have hn : n = 1 := by change n ≤ 1 at width; omega
    have hj : j = 0 := by omega
    simp [hn,hj,initialTerms]
  | succ t ih =>
    simp only [initialTerms]
    split
    next small => exact ih h small.le
    next high =>
      by_cases low : j < 2^t
      · exact dvd_mul_of_dvd_left (blockProduct_dvd low) _
      · have bound : n-2^t ≤ 2^t := by rw [pow_succ] at width; omega
        have hj : j-2^t < n-2^t := by omega
        have eq : a+d*2^t+d*(j-2^t) = a+d*j := by
          rw [Nat.add_assoc, ← Nat.mul_add]; congr 2; omega
        exact dvd_mul_of_dvd_right (eq ▸ ih (a := a+d*2^t) hj bound) _

theorem floorCheck_avoids {n a b bound depth j : Nat} (checked : floorCheck n a b bound depth = true)
    (index : j < (bound-1)/(2*n)) (gt : 1 < 2*n+1+(2*n)*j) :
    ¬ (2*n+1+(2*n)*j) ∣ residual n a b := by
  obtain ⟨width,cop⟩ := of_decide_eq_true checked
  intro div
  have both := Nat.dvd_gcd div (initialTerms_dvd index width)
  rw [cop] at both
  exact gt.ne' (Nat.dvd_one.mp both)

end OddPerfect.FiveThirds.ResidualFloor
