module

public import OddPerfect.FiveThirdsTwelveCappedChecks
import Mathlib.Tactic.Primality

/-!
# The two forbidden outputs above the million bound

BRANCH_MAP: A1. At 10567 and 12763 the same prime occurs in the 2063 and
3329 groups. Each is one modulo three and excludes its row directly.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
open TwelveDisjoint

theorem shared_prime_10567 : Nat.Prime 1838659 := by
  primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2,3,29,10567]},
    .lucas {root := 6, primeFactors := [2,3,587]},
    .lucas {root := 2, primeFactors := [2,293]},
    .lucas {root := 2, primeFactors := [2,73]}])

theorem shared_prime_12763 : Nat.Prime 3982057 := by
  primality (cert := .witnesses [
    .lucas {root := 5, primeFactors := [2,3,13,12763]},
    .lucas {root := 2, primeFactors := [2,3,709]},
    .lucas {root := 2, primeFactors := [2,3,59]}])

/-- Splicing the two Lucas certificates avoids trial division of large
outputs while evaluating the ordinary rows of the same page. -/
theorem shared_page {p n d : ℕ} {pg : List Entry} (prime : d.Prime) (one : d%3=1)
    (arithmetic : 1<d ∧ d.Coprime (65*fixedProduct) ∧ residueAt p n (p-1) d=0)
    (others : (pg.erase (n,d,0)).all (fastCheck p) = true) : pg.all (fastCheck p) = true := by
  apply List.all_eq_true.mpr
  intro e em
  by_cases eq : e=(n,d,0)
  · subst e
    have ne := prime.ne_zero
    simp [fastCheck,ne,arithmetic.1,arithmetic.2.2,prime,one]
    exact arithmetic.2.1
  · exact List.all_eq_true.mp others _ ((List.mem_erase_of_ne eq).2 em)

end OddPerfect.FiveThirds.TwelveCapped
