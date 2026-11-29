module

public import OddPerfect.FiveThirdsFiftyTwoCapacity
import all OddPerfect.FiveThirdsPrefixValuations
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Least nonidentity fifth root modulo the eleventh power of 61

BRANCH_MAP: A1.
Closure: At exponent at least 52, the supplier capacity theorem and this root
bound exclude every case with at most five outside primes all at most a billion.
When 53 divides the length at 61, the resulting large component can be reserved
in the abundancy calculation for the remaining primes.
-/

public section

namespace OddPerfect.FiveThirds

/-- The kernel checks the five powers of the displayed generator. In the cyclic
unit group they exhaust all fifth roots, so none have a representative in the
closed interval from 2 through 2376026742889515825. -/
private theorem fifth_root_interval :
    orbitCertificate (61^11) 2376026742889515826 5 2 2376026742889515825
      (fun _ => true) = true := by decide +kernel

/-- The least positive nonidentity representative is the generator used above. -/
theorem high_fifth_root_size {p : ℕ} (hp : 0 < p) (hne : ¬61 ∣ p-1)
    (hd : 61^11 ∣ p^5-1) : 2376026742889515826 ≤ p := by
  have hp2 : 1 < p := by
    by_contra! small
    have : p = 1 := by omega
    simp [this] at hne
  let := ZMod.isCyclic_units_of_prime_pow 61 (by decide) (by decide) 11
  by_contra! small
  exact exclude_root (by decide) (by decide) hp2 hp2 (by omega)
    (fun _ => true) rfl fifth_root_interval hd

/-- A nonidentity fifth root modulo 61^11 exceeds the abundancy cutoff. -/
theorem billion_lt_high_fifth_root {p : ℕ} (hp : 0 < p) (hne : ¬61 ∣ p-1)
    (hd : 61^11 ∣ p^5-1) : 10^9 < p :=
  lt_of_lt_of_le (by decide) (high_fifth_root_size hp hne hd)

/-- At exponent at least 52 and with at most five outside primes, at least one
outside prime exceeds a billion and has exponent length divisible by five. -/
theorem large_outside_supplier_of_fifty_two_le {v : ℕ} (hv : 0 < v)
    (h : 61 * ArithmeticFunction.sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q % 3 = 1 → q = 61)
    (he : 52 ≤ v.factorization 61) (small : (fiftyTwoOutside v).card ≤ 5) :
    ∃ p ∈ fiftyTwoOutside v, 10^9 < p ∧ 5 ∣ v.factorization p+1 := by
  obtain ⟨p, hp, hne, hlen, hd⟩ := high_supplier_of_fifty_two_le hv h hs he small
  have prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact ⟨p, hp, billion_lt_high_fifth_root prime.pos hne hd, hlen⟩

end OddPerfect.FiveThirds
