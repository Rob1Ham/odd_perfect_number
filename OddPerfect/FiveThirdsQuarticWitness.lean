module

public import OddPerfect.FiveThirdsQuarticCompute

/-!
# Integer witnesses for a full cofactor check

Each offset chooses a possible split of the x-grid. The checker evaluates both
endpoint inequalities even when the split was obtained from an external search.
-/

public section

namespace OddPerfect.FiveThirds

/-- The parameters used in both endpoint inequalities and their finite domain. -/
structure QuarticParameters where
  cN : Nat
  cD : Nat
  dN : Nat
  dD : Nat
  low : Nat
  high : Nat
  ymax : Nat
deriving DecidableEq

/-- A certificate for one value of u. Sixteen 32-bit grid offsets share a word
and the three arrays correspond to exponents one, two and three. -/
structure QuarticWitness where
  u : Nat
  params : QuarticParameters
  words : Array (Array Nat)

/-- A zero offset selects the grid point immediately below the lower endpoint. -/
@[expose] def QuarticWitness.cut (w : QuarticWitness) (k i _M : Nat) : Nat :=
  let word := ((w.words[k-1]?.getD #[])[i/16]?).getD 0
  w.params.low - 6 + 6*((word >>> (32*(i%16))) % (2^32))

/-- Check all possible factors at the parameters recorded in the witness. -/
@[expose] def QuarticWitness.check (w : QuarticWitness) : Bool :=
  let a := w.params
  quarticCheck w.u a.cN a.cD a.dN a.dD a.low a.high a.ymax w.cut

end OddPerfect.FiveThirds
