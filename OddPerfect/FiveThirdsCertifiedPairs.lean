module

public import OddPerfect.FiveThirdsCertifiedPairsTop

/-!
# Kernel-checked second primes after 29

BRANCH_MAP: A1.
Closure: Exclude the certified ordered pairs from the eight-prime residual support and remove their checks from the thirteen-prime implication.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal

/-- Every listed second prime passes the exact interval test in the public reduction. -/
@[expose] def certified29 : List ℕ := certifiedTop29

theorem certified29_all : certified29.all pairCheck29 = true := certifiedTop29_all

end OddPerfect.FiveThirds.EightTerminal
