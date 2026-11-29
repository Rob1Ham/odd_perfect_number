module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Primality

/-!
# An actual order-five supplier with exactly eighteen copies of 61

BRANCH_MAP: A1. Closure: refute the proposed exclusion that every prime
supplier at the required eighteenth lift has a further prime output one
modulo three. This is a single component of a proposed witness.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction

abbrev eighteenCopySupplier : ℕ := 500293945171359470010802045961859756569

abbrev eighteenCopyTarget : ℕ :=
  11173265033053084206373591395698564126051821945135654682750682133382972867522861961230638140767803474477852715399082289541

private theorem control_supplier_prime : Nat.Prime eighteenCopySupplier := by
  primality (cert := .witnesses [
    .lucas {root := 3, primeFactors := [2, 2, 2, 62536743146419933751350255745232469571]},
    .lucas {root := 7, primeFactors := [2, 5, 7, 7, 7, 7, 17, 19, 29, 278062600186205525958745685371]},
    .lucas {root := 3, primeFactors := [2, 3, 5, 23, 41, 1286992127059, 7637192579567]},
    .lucas {root := 7, primeFactors := [2, 3, 11, 47, 3581, 115859]},
    .lucas {root := 2, primeFactors := [2, 2, 5, 179]},
    .lucas {root := 2, primeFactors := [2, 53, 1093]},
    .lucas {root := 5, primeFactors := [2, 2, 3, 7, 13]},
    .lucas {root := 5, primeFactors := [2, 11, 11, 31558647023]},
    .lucas {root := 5, primeFactors := [2, 7, 37, 3329, 18301]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 2, 2, 2, 2, 2, 13]},
    .lucas {root := 6, primeFactors := [2, 2, 3, 5, 5, 61]}])

private theorem control_target_prime : Nat.Prime eighteenCopyTarget := by
  primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2, 2, 5, 17, 421, 25951, 1064333, 48081371797, 58777432606259148220355779876212638803049459399337041524257352464370584653263484803051402413911]},
    .lucas {root := 3, primeFactors := [2, 3, 5, 5, 173]},
    .lucas {root := 2, primeFactors := [2, 2, 266083]},
    .lucas {root := 2, primeFactors := [2, 3, 61, 727]},
    .lucas {root := 2, primeFactors := [2, 2, 3, 3, 3, 17, 26188111]},
    .lucas {root := 3, primeFactors := [2, 3, 3, 3, 3, 3, 5, 13, 829]},
    .lucas {root := 11, primeFactors := [2, 5, 11, 43, 2447, 6733, 754235357462224330096299633277313147309324078180545007262007475906419160688612287917]},
    .lucas {root := 5, primeFactors := [2, 1223]},
    .lucas {root := 5, primeFactors := [2, 13, 47]},
    .lucas {root := 2, primeFactors := [2, 2, 3, 3, 11, 17]},
    .lucas {root := 11, primeFactors := [2, 2, 3, 609538261, 2216696849, 1836587477, 227915331667, 111130484178544695509811750732852806859736043]},
    .lucas {root := 2, primeFactors := [2, 2, 3, 5, 10158971]},
    .lucas {root := 6, primeFactors := [2, 5, 1015897]},
    .lucas {root := 15, primeFactors := [2, 2, 2, 3, 7, 6047]},
    .lucas {root := 5, primeFactors := [2, 3023]},
    .lucas {root := 5, primeFactors := [2, 1511]},
    .lucas {root := 11, primeFactors := [2, 5, 151]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 2, 2503, 55351]},
    .lucas {root := 3, primeFactors := [2, 3, 3, 139]},
    .lucas {root := 7, primeFactors := [2, 3, 3, 3, 5, 5, 41]},
    .lucas {root := 2, primeFactors := [2, 2, 137, 853, 3929]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 491]},
    .lucas {root := 2, primeFactors := [2, 3, 11, 3453262601]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 5, 5, 17266313]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 7, 308327]},
    .lucas {root := 5, primeFactors := [2, 31, 4973]},
    .lucas {root := 2, primeFactors := [2, 2, 11, 113]},
    .lucas {root := 2, primeFactors := [2, 7, 73, 73, 43019, 34625746074018714420331218869941753]},
    .lucas {root := 2, primeFactors := [2, 137, 157]},
    .lucas {root := 5, primeFactors := [2, 2, 2, 3, 3, 13, 251, 28806431417, 5116348385248245121]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 7, 3583, 143567]},
    .lucas {root := 3, primeFactors := [2, 3, 3, 199]},
    .lucas {root := 5, primeFactors := [2, 23, 3121]},
    .lucas {root := 7, primeFactors := [2, 2, 2, 2, 3, 5, 13]},
    .lucas {root := 13, primeFactors := [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 43, 59, 79, 4431901169]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 2, 276993823]},
    .lucas {root := 3, primeFactors := [2, 3, 7, 6595091]},
    .lucas {root := 6, primeFactors := [2, 5, 19, 103, 337]}])

/-- The prime p supplies exactly eighteen copies at exponent four, and its
only other factors are the distinct primes 41 and q, both five modulo six. -/
theorem checked_eighteen_copy_component :
    Nat.Prime eighteenCopySupplier ∧ Nat.Prime eighteenCopyTarget ∧
    10^32 < eighteenCopySupplier ∧ 10^32 < eighteenCopyTarget ∧
    eighteenCopySupplier % 6 = 5 ∧ eighteenCopyTarget % 6 = 5 ∧
    eighteenCopySupplier % 61 ≠ 1 ∧ ¬61 ∣ 41*eighteenCopyTarget ∧
    sigma 1 (eighteenCopySupplier^4) = 61^18*41*eighteenCopyTarget := by
  refine ⟨control_supplier_prime, control_target_prime, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  rw [sigma_one_apply_prime_pow control_supplier_prime]
  decide +kernel

end OddPerfect.FiveThirds
