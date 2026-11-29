module

public import OddPerfect.FiveThirdsQuarticWitness

/-!
# Quartic certificates with a lower bound on the second-largest prime

BRANCH_MAP: ROOT (five-thirds).
Closure: Bounding y below by Y0 caps every cofactor M in Φ₅(x) = M y^k at
Φ₅(Z)/Y0^k. Each surviving cofactor is checked at its certified x-grid cut.
-/

public section

namespace OddPerfect.FiveThirds

/-- Enumerate the fixed products below the sharper cap. The position of an
entry is determined by its exponent of u and then its fixed product. -/
@[expose] def quarticMatchesTight (u k L Z V Y0 : Nat) : List Nat :=
  let e := if u%5=1 ∧ 1<u ∧ u.Coprime quarticFixedBaseProduct then 7 else 0
  (List.range (e+1)).flatMap fun j =>
    quarticFixedTable.collect (u^j) (prefixQuartic L) (prefixQuartic Z / Y0^k)
      (V^k) (2^k%3)

/-- A cut must exclude every cofactor compatible with the stated bound on y. -/
@[expose] def quarticCheckTight (u cN cD dN dD L Z V Y0 : Nat)
    (cut : Nat → Nat → Nat → Nat) : Bool :=
  (List.range 4).all fun k =>
    (quarticMatchesTight u k L Z V Y0).zipIdx.all fun mi =>
      quarticCrossing cN cD dN dD mi.1 k L Z V (cut k mi.2 mi.1)

/-- The row and the integer threshold strictly below y. -/
structure TightQuarticWitness where
  row : QuarticWitness
  threshold : Nat

/-- Both the x-grid floor and the certified threshold give lower bounds on y. -/
@[expose] def TightQuarticWitness.check (w : TightQuarticWitness) : Bool :=
  let a := w.row.params
  quarticCheckTight w.row.u a.cN a.cD a.dN a.dD a.low a.high a.ymax
    (max (a.low+1) (w.threshold+1)) w.row.cut

end OddPerfect.FiveThirds
