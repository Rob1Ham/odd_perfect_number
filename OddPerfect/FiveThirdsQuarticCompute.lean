module

public import OddPerfect.FiveThirdsQuarticTable

/-!
# Arithmetic used by recurring-support quartic certificates

BRANCH_MAP: ROOT (five-thirds).
Closure: Each verified row uses these computations to test all its eligible
quartic cofactors. The covering and crossing proofs are in FiveThirdsQuarticCheck.
-/

public section

namespace OddPerfect.FiveThirds

/-- The fifth cyclotomic polynomial evaluated at a natural base. -/
@[expose] def prefixQuartic (x : Nat) : Nat := ((x+1)*x+1)*x^2+x+1

abbrev quarticFixedBaseProduct : Nat := 61*131*251*5231*21491

@[expose] def quarticProductRows (u : Nat) : List (Nat × Nat) :=
  [(61,3),(131,20),(251,18),(5231,12),(21491,10),
    (u,if u%5=1 ∧ 1<u ∧ u.Coprime quarticFixedBaseProduct then 7 else 0)]

@[expose] def extendQuarticProducts (cap : Nat) (values : List Nat) (row : Nat × Nat) : List Nat :=
  values.flatMap fun n =>
    ((List.range (row.2+1)).map (fun i => n*row.1^i)).filter (fun z => decide (z ≤ cap))

/-- Expand one base at a time, retaining the input order and using ascending
exponents at each extension. The last base contributes only at residue one modulo five. -/
@[expose] def quarticProducts (u cap : Nat) : List Nat := (quarticProductRows u).foldl (extendQuarticProducts cap) [1]

/-- Least integer at least a and 11 modulo 30. -/
@[expose] def roundUpEleven (a : Nat) := 11 + 30*((a+18)/30)
/-- Largest integer at most a and 11 modulo 30, with zero for the empty range. -/
@[expose] def roundDownEleven (a : Nat) := if a < 11 then 0 else 11 + 30*((a-11)/30)

/-- Binary search for a candidate fourth root. Its two neighboring powers are
checked independently by the crossing certificate. -/
@[expose] def quarticRootGuess (M : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if hi ≤ lo+1 then lo else
      let mid := (lo+hi)/2
      if mid^4 ≤ M then quarticRootGuess M fuel mid hi
      else quarticRootGuess M fuel lo mid

/-- Certified exclusion of the two halves of a grid. At exponent zero only
the integer fourth root of M can be x. Otherwise n is the last left grid point. -/
@[expose] def quarticCrossing (cN cD dN dD M k L Z V n : Nat) : Bool :=
  if k=0 then
    let r := quarticRootGuess M 36 0 (Z+1)
    decide (r^4 ≤ M ∧ M < (r+1)^4 ∧ ¬(L ≤ r ∧ r ≤ Z ∧ r%6=5 ∧ prefixQuartic r=M))
  else
    let leftN := cD*n^4
    let leftD := leftN-cN*prefixQuartic n
    let yl := roundUpEleven ((leftN+leftD-1)/leftD)
    let v := n+6
    let rightN := dD*v^4
    let rightD := rightN-dN*prefixQuartic v
    let yh := roundDownEleven (if rightD=0 then V else min V (rightN/rightD))
    decide (n%6=5 ∧ (n<L ∨ leftD=0 ∨ prefixQuartic n < M*yl^k) ∧
      (Z<v ∨ M*yh^k < prefixQuartic v))

/-- Cofactors are ordered by increasing exponent of u and then increasing
fixed prime product. The size and residue tests are applied before a cut is read. -/
@[expose] def quarticMatches (u k L Z V : Nat) : List Nat :=
  let e := if u%5=1 ∧ 1<u ∧ u.Coprime quarticFixedBaseProduct then 7 else 0
  (List.range (e+1)).flatMap fun j =>
    quarticFixedTable.collect (u^j) (prefixQuartic L) (prefixQuartic Z / (L+1)^k)
      (V^k) (2^k%3)

/-- Check the possible powers of y and the complete list of cofactors within
the size bound. The supplied cut is checked for each surviving pair. -/
@[expose] def quarticCheck (u cN cD dN dD L Z V : Nat) (cut : Nat → Nat → Nat → Nat) : Bool :=
  (List.range 4).all fun k =>
    (quarticMatches u k L Z V).zipIdx.all fun mi =>
      quarticCrossing cN cD dN dD mi.1 k L Z V (cut k mi.2 mi.1)

end OddPerfect.FiveThirds
