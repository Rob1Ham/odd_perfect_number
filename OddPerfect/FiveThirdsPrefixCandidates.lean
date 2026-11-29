module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Finset.Card

/-!
# Counting admissible fourth primes in the 29, 251, 5231 prefix

BRANCH_MAP: ROOT (five-thirds).

Closure: Enumerating the full interval fixes the finite domain on which a
separate exclusion argument must close the branch.
-/

public section

namespace OddPerfect.FiveThirds

/-- All possible fourth primes from the interval and congruence conditions. -/
@[expose] def prefixCandidates : Finset ℕ :=
  let stride : ℕ ↪ ℕ := ⟨fun i => 5794133 + 6*i, fun _ _ h => by dsimp at h; omega⟩
  ((Finset.range 2019).map stride).filter (fun n => n.gcd (Nat.factorial 2410) = 1)

private theorem prefix_prime_iff {n : ℕ} (hlo : 5794131 ≤ n) (hhi : n ≤ 5806242) :
    n.gcd (Nat.factorial 2410) = 1 ↔ n.Prime := by
  change n.Coprime _ ↔ _
  constructor
  · intro hg
    by_contra hn
    have hfac := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hg
    have hpow := Nat.pow_le_pow_left (show 2410 ≤ n.minFac by omega) 2
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    omega
  · exact fun h => h.coprime_factorial_of_lt (by omega)

/-- The enumeration is exact in both directions, including both interval endpoints. -/
theorem mem_prefixCandidates_iff {u : ℕ} : u ∈ prefixCandidates ↔
    5794131 ≤ u ∧ u ≤ 5806242 ∧ u.Prime ∧ u % 6 = 5 := by
  rw [prefixCandidates, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hc⟩
    change (5794133 + 6*i).gcd _ = 1 at hc
    change 5794131 ≤ 5794133 + 6*i ∧ 5794133 + 6*i ≤ 5806242 ∧
      (5794133 + 6*i).Prime ∧ (5794133 + 6*i) % 6 = 5
    have hlt := Finset.mem_range.mp hi
    exact ⟨by omega, by omega, (prefix_prime_iff (by omega) (by omega)).mp hc, by omega⟩
  · rintro ⟨hlo,hhi,hp,hmod⟩
    refine ⟨⟨(u-5794133)/6, Finset.mem_range.mpr (by omega), ?_⟩, (prefix_prime_iff hlo hhi).mpr hp⟩
    change 5794133 + 6*((u-5794133)/6) = u
    omega

set_option maxRecDepth 20000 in
/-- Exactly 394 primes satisfy the closed interval and residue conditions. -/
theorem prefixCandidates_card : prefixCandidates.card = 394 := by decide +kernel

end OddPerfect.FiveThirds
