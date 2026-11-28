module

public import OddPerfect.FiveThirdsReduction
import OddPerfect.ChainAbundancy
import Mathlib.Tactic.NormNum.Prime

/-!
# Abundancy bounds at the smallest residual prime

BRANCH_MAP: A1.
Closure: with at most nine residual primes, reserving a prime above seven
trillion excludes every support with least prime above 113.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

set_option maxHeartbeats 800000

private abbrev comparisonPrimes : Finset ℕ := {137,149,167,173,179,191}

private theorem eligible_before_191 : ∀ i : Fin 191, 113 < i.val → i.val.Prime → i.val%3 = 2 →
        i.val ≠ 131 → i.val ∈ comparisonPrimes := by decide +kernel

/-- The six largest eligible limiting factors after reserving 131, 21491 and
a prime above seven trillion cannot reach the required residual ratio. -/
theorem residual_small_prime_of_large_prime {u P : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q % 3 = 2) (hk : u.primeFactors.card ≤ 9)
    (hP : P ∈ u.primeFactors) (hlarge : 7000000000000 < P) :
    ∃ q ∈ u.primeFactors, q ≤ 113 := by
  by_contra! hsmall
  obtain ⟨h1,h2⟩ := FiveThirdsCofactor.residual_forced_primes h
  have h131 : 131 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h1,hu⟩
  have hr : 21491 ∈ u.primeFactors.erase 131 := mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,h2,hu⟩⟩
  let F := (u.primeFactors.erase 131).erase 21491
  have hPF : P ∈ F := mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hP⟩⟩
  have hcard : (F.erase P).card ≤ comparisonPrimes.card := by
    rw [card_erase_of_mem hPF]
    dsimp [F]
    rw [card_erase_of_mem hr, card_erase_of_mem h131]
    have : comparisonPrimes.card = 6 := by decide
    omega
  have hbound := prod_primeAbundancyLimit_le_of_cut (b := 191) (by decide) (F.erase P) comparisonPrimes hcard
  have himp : ∀ q ∈ (F.erase P) \ comparisonPrimes, 191 ≤ q := by
    intro q hq
    obtain ⟨hmem,hex⟩ := mem_sdiff.mp hq
    have htail := mem_of_mem_erase hmem
    have hmid := mem_of_mem_erase htail
    have hsource := mem_of_mem_erase hmid
    have hne := ne_of_mem_erase hmid
    have hprime := Nat.prime_of_mem_primeFactors hsource
    have hmod := hs q hsource
    have hlo := hsmall q hsource
    by_contra! hlt
    exact hex (eligible_before_191 ⟨q,hlt⟩ hlo hprime hmod hne)
  have hupper := hbound himp (fun q hq => by
    have hm := (mem_sdiff.mp hq).1
    simp only [comparisonPrimes, mem_insert, mem_singleton] at hm
    omega)
  have hlim := FactorBudget.abundancy_lt_prod_limits (m := u)
    ((by decide : 1 < 131).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) h1))
  have hratio : (sigma 1 u : ℚ) / u = (2950753 / 2815321 : ℚ) := by
    rw [div_eq_div_iff (by exact_mod_cast hu) (by norm_num)]
    exact_mod_cast (show sigma 1 u * 2815321 = 2950753*u by
      rw [Nat.mul_comm (sigma 1 u)]; exact h)
  rw [hratio, ← mul_prod_erase _ primeAbundancyLimit h131, ← mul_prod_erase _ primeAbundancyLimit hr] at hlim
  change _ < _ * (_ * F.prod primeAbundancyLimit) at hlim
  rw [← mul_prod_erase _ primeAbundancyLimit hPF] at hlim
  have hLP := primeAbundancyLimit_antitone (by decide : 1 < 7000000000000) hlarge.le
  have hpos (n : ℕ) : 0 ≤ primeAbundancyLimit n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcap := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul hLP hupper (prod_nonneg (fun q _ => hpos q)) (hpos _)) (hpos 21491)) (hpos 131)
  have hnum : primeAbundancyLimit 131 * (primeAbundancyLimit 21491 *
      (primeAbundancyLimit 7000000000000 * comparisonPrimes.prod primeAbundancyLimit)) <
      (2950753/2815321 : ℚ) := by decide +kernel
  exact (lt_irrefl _) ((hlim.trans_le hcap).trans hnum)

end OddPerfect.FiveThirds
