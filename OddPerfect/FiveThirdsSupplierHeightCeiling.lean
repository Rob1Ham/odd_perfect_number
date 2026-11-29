module

public import OddPerfect.FiveThirdsRankHeight
import all OddPerfect.FiveThirdsRankHeight
import all OddPerfect.FiveThirdsPrefixSize
import all OddPerfect.FiveThirdsPrefixValuations
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# The largest possible fifth-power lift at a cofactor prime

BRANCH_MAP: A1. Four copies of a prime and its component divisor sum
cannot fit the existing cofactor height at a fifth-power lift of 2766.
At a lift of 462 the same comparison excludes exponent 24 or greater.
-/

public section
namespace OddPerfect.FiveThirds.SupplierHeight
open Finset ArithmeticFunction

set_option exponentiation.threshold 23000
set_option maxRecDepth 32000

private abbrev bound : ℕ := max ((1040*61*200)^(2^12))
  ((1040*(61*59100838626068693*10^17))^(2^10))

private theorem cofactor_height {v s : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (small : v.primeFactors.card ≤ 8)
    (ms : s ∈ v.primeFactors) (large : 10^32 < s) (height : 190 ≤ v.factorization 61) :
    1040*v ≤ bound := by
  by_cases seven : v.primeFactors.card ≤ 7
  · have m61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
      ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩
    obtain ⟨a,ha,low⟩ := second_small_base hv h small m61
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    have sub : ({61,a} : Finset ℕ) ⊆ v.primeFactors := by
      intro p hp
      rcases mem_insert.mp hp with rfl|tail
      · exact m61
      · exact (mem_singleton.mp tail) ▸ mem
    have cut : ∀ p ∈ ({61,a} : Finset ℕ), p ≤ 200 := by simp [low]
    have card : ({61,a} : Finset ℕ).card=2 := by simp [ne.symm]
    have prod : ({61,a} : Finset ℕ).prod id ≤ 61*200 := by
      rw [prod_insert (by simpa using ne.symm),prod_singleton]
      exact Nat.mul_le_mul_left 61 low
    exact (cofactor_height_from_chosen_primes (k:=12) hv h small _ sub cut prod
      (by decide) (by decide) (by omega)).trans (le_max_left _ _)
  · have eight : v.primeFactors.card=8 := by omega
    obtain ⟨D,sub,sz,prod⟩ := four_small_bases hv h hs eight ms large height
    exact (eight_prime_height hv h hs eight sub sz prod).trans (le_max_right _ _)

/-- A seed fifth root modulo 61, lifted by doubling the precision.
For m a power of 61, (4m+1)/5 is the inverse of 5 modulo m.
The orbit certificates below check the period and all representatives. -/
private def liftedRoot : ℕ → ℕ
  | 0 => 9
  | i+1 =>
    let m := 61^(2^(i+1))
    let x := liftedRoot i
    x * (m+6 - x^5%m) * ((4*m+1)/5) % m

private def leastRoot (height : ℕ) : ℕ :=
  let m := 61^height
  let x := liftedRoot 12 % m
  min (min x (x^2%m)) (min (x^3%m) (x^4%m))

private theorem orbit462 : orbitCertificate (61^462) (leastRoot 462) 5 2 ((leastRoot 462)-1)
    (fun _ => true) = true := by decide +kernel

private theorem size462 {p : ℕ} (hp : 1 < p) (lift : 61^462 ∣ p^5-1) :
    bound < 16*p^48 := by
  let := ZMod.isCyclic_units_of_prime_pow 61 (by decide) (by decide) 462
  have low : (leastRoot 462) ≤ p := by
    by_contra! less
    exact exclude_root (by decide +kernel) (by decide) hp hp (by omega) (fun _ => true) rfl orbit462 lift
  exact (show bound < 16*(leastRoot 462)^48 by decide +kernel).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _))

private theorem orbit2766 : orbitCertificate (61^2766) (leastRoot 2766) 5 2 ((leastRoot 2766)-1)
    (fun _ => true) = true := by decide +kernel

private theorem size2766 {p : ℕ} (hp : 1 < p) (lift : 61^2766 ∣ p^5-1) :
    bound < 16*p^8 := by
  let := ZMod.isCyclic_units_of_prime_pow 61 (by decide) (by decide) 2766
  have low : (leastRoot 2766) ≤ p := by
    by_contra! less
    exact exclude_root (by decide +kernel) (by decide) hp hp (by omega) (fun _ => true) rfl orbit2766 lift
  exact (show bound < 16*(leastRoot 2766)^8 by decide +kernel).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _))

/-- Every actual cofactor prime fails the fifth-power congruence at height 2766. -/
theorem cofactor_lift_ceiling {v s p : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (small : v.primeFactors.card ≤ 8)
    (ms : s ∈ v.primeFactors) (large : 10^32 < s) (height : 190 ≤ v.factorization 61)
    (mem : p ∈ v.primeFactors) : ¬61^2766 ∣ p^5-1 := by
  intro lift
  have prime := Nat.prime_of_mem_primeFactors mem
  have four := FortyOneThreeLarge.four_le hv h hs mem
  have square := cofactor_component_square_le hv h mem
  have lower : p^8 ≤ p^(2*v.factorization p) := Nat.pow_le_pow_right prime.pos (by omega)
  have scaled := Nat.mul_le_mul_left 16 (lower.trans square)
  rw [←Nat.mul_assoc] at scaled
  exact (size2766 prime.one_lt lift).not_ge (scaled.trans (cofactor_height hv h hs small ms large height))

/-- At height 462, a supplier whose actual length is divisible by five has exponent four. -/
theorem cofactor_lift_462_quartic {v s p : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (small : v.primeFactors.card ≤ 8)
    (ms : s ∈ v.primeFactors) (large : 10^32 < s) (height : 190 ≤ v.factorization 61)
    (mem : p ∈ v.primeFactors) (lift : 61^462 ∣ p^5-1) (five : 5 ∣ v.factorization p+1) :
    v.factorization p = 4 := by
  have prime := Nat.prime_of_mem_primeFactors mem
  have rem := cofactor_exponents_mod_six hv h hs mem
  have cap : v.factorization p < 24 := by
    by_contra! ge
    have lower : p^48 ≤ p^(2*v.factorization p) := Nat.pow_le_pow_right prime.pos (by omega)
    have scaled := Nat.mul_le_mul_left 16 (lower.trans (cofactor_component_square_le hv h mem))
    rw [←Nat.mul_assoc] at scaled
    exact (size462 prime.one_lt lift).not_ge (scaled.trans (cofactor_height hv h hs small ms large height))
  omega

end OddPerfect.FiveThirds.SupplierHeight
