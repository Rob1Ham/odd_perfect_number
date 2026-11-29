module

public import OddPerfect.FiveThirdsFixedExponentClosure
public import OddPerfect.FiveThirdsForkCertificate
import all OddPerfect.FiveThirdsSixtyOneFourthLengthThree
import OddPerfect.SizeIndex160.Primes13

/-!
# An excluded length at 3 in the two-fourth-power family

BRANCH_MAP: ROOT. Exclude every exponent E at three with 101 dividing E+1
in the exact-five, two-fourth-power branch, thereby deciding the first fixed
exponent E=100. The large prime is already certified in the project prime
bank. Its quadratic divisor sum forces the excluded prime 277.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

private abbrev length101Prime : ℕ := 50316775668019759306202964023

private theorem length101_prime : length101Prime.Prime :=
  IndexComponent.Size160.bankLeaf150.prime_of_contains IndexComponent.Size160.bankLeaf150_valid
    (by decide +kernel)

set_option maxRecDepth 2000 in
/-- A 101-divisible length forces the prime 277 through a square component. -/
theorem FiveThirdsSupplierChain.no_three_length_101 {N p : ℕ} (c : FiveThirdsSupplierChain N p) :
    ¬101∣N.factorization 3+1 := by
  intro h
  have q := length_target (k:=100) c.perfect Nat.prime_three length101_prime (by decide)
    (by decide +kernel) h
  have qp : length101Prime≠p := by
    have h8 : length101Prime%15=8 := by decide
    have h1 := c.p15
    omega
  have next := c.step length101Prime (Nat.dvd_of_mem_primeFactors q) length101_prime (by decide)
    (by decide) qp 277 (by decide) (by decide) (by decide +kernel)
  exact c.fork_no_prime_le_1000 (by decide : Nat.Prime 277) (by decide) (by decide) next

/-- With exact exponent one at 5 and at most two distinct prime fourth
powers, the length at 3 is never a multiple of 101. -/
theorem five_thirds_no_three_length_101 {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) :
    ¬101∣N.factorization 3+1 := by
  obtain ⟨_,c⟩ := exists_five_thirds_supplier_chain ho hN h5 cap
  exact c.no_three_length_101

/-- The fixed-exponent decision at E=100 is false. -/
theorem fixedThreeExists_100_eq_false : fixedThreeExists 100=false := by
  apply Bool.eq_false_iff.mpr
  intro test
  obtain ⟨N,ho,hN,h5,h3,cap⟩ := (fixedThreeExists_iff 100).mp test
  exact five_thirds_no_three_length_101 ho hN h5 cap (by simp [h3])

end OddPerfect.FiveThirds
