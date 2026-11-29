module

public import OddPerfect.FiveThirdsTwentyNineFinite

/-!
# Four certified second primes after 29

BRANCH_MAP: A1.
Closure: Exclude the certified ordered pairs from the eight-prime residual support and remove their checks from the thirteen-prime implication.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem first : [683].all pairCheck29 = true := by decide +kernel

private theorem nextThree : [677, 659, 653].all pairCheck29 = true := by decide +kernel

/-- These four individual pair tests have kernel certificates. -/
@[expose] def certifiedTop29 : List ℕ := [683] ++ [677, 659, 653]

theorem certifiedTop29_all : certifiedTop29.all pairCheck29 = true := by
  simp only [certifiedTop29, List.all_append, first, nextThree, Bool.and_self]

end OddPerfect.FiveThirds.EightTerminal
