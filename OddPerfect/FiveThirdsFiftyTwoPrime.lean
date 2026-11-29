module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Primality

/-!
# The large prime in σ(61⁵²)

BRANCH_MAP: A1.
Closure: certify every prime in σ(61^52) so that excluding 5,13,61 supply from
its three named prime factors proves no forced prime from the entire block can
supply them.
-/

public section

namespace OddPerfect.FiveThirds

/-- Largest prime factor of the length-53 sum at 61. -/
abbrev largeLength53Factor : ℕ := 2799184268335147360617347079224746490992349612030418707511487619441500331513883799676243

set_option maxHeartbeats 4000000 in
/-- Lucas certificates for the large factor in the length-53 geometric sum at 61. -/
theorem fifty_two_large_output_prime :
    Nat.Prime largeLength53Factor := by
  unfold largeLength53Factor
  primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2, 7, 53, 103, 191801, 18255399817, 624908522957, 2096267255418499739, 7985186137090341700127959609098845387]},
    .lucas {root := 3, primeFactors := [2, 5, 7, 137]},
    .lucas {root := 10, primeFactors := [2, 3, 17, 4789, 9343]},
    .lucas {root := 2, primeFactors := [2, 3, 7, 19]},
    .lucas {root := 5, primeFactors := [2, 3, 173]},
    .lucas {root := 2, primeFactors := [2, 181, 223, 491, 7883]},
    .lucas {root := 2, primeFactors := [2, 7, 563]},
    .lucas {root := 2, primeFactors := [2, 100733, 672817, 15464929]},
    .lucas {root := 2, primeFactors := [2, 25183]},
    .lucas {root := 5, primeFactors := [2, 3, 1399]},
    .lucas {root := 13, primeFactors := [2, 3, 233]},
    .lucas {root := 10, primeFactors := [2, 3, 107, 131]},
    .lucas {root := 11, primeFactors := [2, 3, 161093]},
    .lucas {root := 3, primeFactors := [2, 17, 23, 103]},
    .lucas {root := 2, primeFactors := [2, 133319, 184353285658249, 162447158353605403]},
    .lucas {root := 7, primeFactors := [2, 191, 349]},
    .lucas {root := 23, primeFactors := [2, 3, 7, 541, 8347147]},
    .lucas {root := 2, primeFactors := [2, 3, 439, 3169]},
    .lucas {root := 7, primeFactors := [2, 3, 11]},
    .lucas {root := 19, primeFactors := [2, 3, 17, 34871, 45671738681]},
    .lucas {root := 7, primeFactors := [2, 5, 11, 317]},
    .lucas {root := 3, primeFactors := [2, 5, 19, 60094393]},
    .lucas {root := 10, primeFactors := [2, 3, 43, 58231]},
    .lucas {root := 6, primeFactors := [2, 3, 5, 647]}])

end OddPerfect.FiveThirds
