module

public import OddPerfect.FiveThirdsIntervalCover

/-!
# Factor intervals for small residual supports

BRANCH_MAP: A1.
Closure: Record the exponent intervals and normalized endpoints for finite enumeration.
-/

public section
namespace OddPerfect.FiveThirds
open SpoofBox IntervalCheck

/-- Narrow only those exponent ranges on which a terminal interval can depend. -/
@[expose] def sparseChoices (ban83 : Bool) (p : ℕ) : List (Ratio × Ratio) :=
  if p = (if ban83 then 59 else 29) then choices ban83 p
  else if (if ban83 then [59,89,107,113] else [29,47,59,263]).contains p then
    [(finite p 4,finite p 4),(finite p 6,up p)]
  else
    let m := if p%5 = 1 ∨ (ban83=true ∧ p=83) then 6 else 4
    [(finite p m,up p)]

/-- Outward bounds for the normalized fixed factors on a denominator of 10²⁴. -/
@[expose] def closedLower : Ratio := ⟨961486552490050111042164,1000000000000000000000000⟩
@[expose] def closedUpper : Ratio := ⟨961486552490187466263954,1000000000000000000000000⟩

@[expose] def sparseCheck (b : Bool) (n start : ℕ) :=
  partialIndexCheck (sparseChoices b) (fun xs => xs == exception) n start closedLower closedUpper []

end OddPerfect.FiveThirds
