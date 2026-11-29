module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Primality

/-!
# The 155-digit prime factor at length 89 on base 61

BRANCH_MAP: A1. Closure: the prime labelled p155 in the published minus row
61,89 is one modulo three. Every multiple of 89 as an exponent length at 61
forces that output into the cofactor. The integer, its divisibility and the
Lucas witnesses below can be verified independently of a factor database.
-/

public section
namespace OddPerfect.FiveThirds

/-- The factor labelled p155 in the Brent–Montgomery–te Riele table. -/
abbrev largeLength89Factor : ℕ :=
  73004735964705042068814643307796564935889091565596520218261053278055679104290197628217951566809162828702260699073627697676660026688517389942561844507382131

theorem length_eighty_nine_output_prime : Nat.Prime largeLength89Factor := by
  primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2, 3, 5, 7, 7, 13, 29, 89, 127, 163, 3194445196584794470127, 157206801999602197425127, 4459715209905540504764807, 137859083400111599132070282076202783, 231580362713136504408078784662189631907]},
    .lucas {root := 3, primeFactors := [2, 3, 181, 211, 193937, 3537515726863]},
    .lucas {root := 3, primeFactors := [2, 3, 13, 419, 1279, 84629]},
    .lucas {root := 2, primeFactors := [2, 2, 21157]},
    .lucas {root := 2, primeFactors := [2, 2, 3, 41, 43]},
    .lucas {root := 3, primeFactors := [2, 3, 3, 71]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 2, 17, 23, 31]},
    .lucas {root := 5, primeFactors := [2, 13, 17, 37334249, 270257302244807]},
    .lucas {root := 5, primeFactors := [2, 41, 107, 30802063169]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 2, 2, 2, 233, 277, 7457]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 2, 2, 233]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 7, 666683]},
    .lucas {root := 2, primeFactors := [2, 333341]},
    .lucas {root := 2, primeFactors := [2, 2, 5, 7, 2381]},
    .lucas {root := 3, primeFactors := [2, 2, 5, 7, 17]},
    .lucas {root := 5, primeFactors := [2, 466967803, 5796379591, 25466052784999067]},
    .lucas {root := 11, primeFactors := [2, 3, 7, 29, 151, 2539]},
    .lucas {root := 2, primeFactors := [2, 3, 3, 3, 47]},
    .lucas {root := 2, primeFactors := [2, 487, 17321, 1509488179]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 5, 433]},
    .lucas {root := 2, primeFactors := [2, 3, 11, 22871033]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 37, 77267]},
    .lucas {root := 2, primeFactors := [2, 7, 5519]},
    .lucas {root := 13, primeFactors := [2, 31, 89]},
    .lucas {root := 7, primeFactors := [2, 3, 5, 19, 103, 98729]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 7, 41, 43]},
    .lucas {root := 2, primeFactors := [2, 115790181356568252204039392331094815953]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 2, 7, 11, 587, 160111647044968157763500564629603]},
    .lucas {root := 2, primeFactors := [2, 3, 6343, 58217, 5623347473, 12850860863509]},
    .lucas {root := 3, primeFactors := [2, 3, 7, 151]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 19, 383]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 2, 241, 1458337]},
    .lucas {root := 5, primeFactors := [2, 2, 2, 2, 2, 3, 11, 1381]},
    .lucas {root := 2, primeFactors := [2, 2, 3, 5, 23]},
    .lucas {root := 2, primeFactors := [2, 2, 3, 47, 22785214297]},
    .lucas {root := 5, primeFactors := [2, 2, 2, 3, 13, 107, 682519]},
    .lucas {root := 15, primeFactors := [2, 3, 19, 5987]},
    .lucas {root := 2, primeFactors := [2, 41, 73]},
    .lucas {root := 5, primeFactors := [2, 37, 257, 45119, 3722812240853]},
    .lucas {root := 2, primeFactors := [2, 2, 337, 953, 2897933]},
    .lucas {root := 2, primeFactors := [2, 2, 257, 2819]},
    .lucas {root := 2, primeFactors := [2, 1409]},
    .lucas {root := 3, primeFactors := [2, 2, 2, 2, 2, 2, 2, 11]},
    .lucas {root := 7, primeFactors := [2, 17, 1327]},
    .lucas {root := 3, primeFactors := [2, 3, 13, 17]}])

end OddPerfect.FiveThirds
