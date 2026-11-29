module

public import OddPerfect.FiveThirdsEightPrefixInterval

/-!
# Finite exponent choices above the least free base 41

BRANCH_MAP: A1.
Closure: specify the exact exponent intervals and integer endpoints used to
test the sorted residual lists whose first free prime is 41.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

@[expose] def trials41 : List ℕ := [5,7,11,17,19,23,29,31,37,43,67,79]

/-- Only split exponents that can affect the terminal comparison at the given
second base. The exponent-four endpoint already covers the other primes. -/
@[expose] def scale41 (b p : ℕ) : ℕ :=
  if b=89 && p=89 then p^8 else
  let separateFour := match b with
    | 71 => [2531,2543,2549,2579,2699,2837]
    | 83 => [83]
    | 89 => [479]
    | 101 => [227,239,263]
    | 107 => [107,197]
    | _ => []
  if separateFour.contains p then p^6 else 1

@[expose] def choose41 (b p : ℕ) := picks trials41 (scale41 b p) p

@[expose] def start41 (b : ℕ) : List Frame :=
  prefixFrames (choose41 b) b [41,b] prefixLower prefixUpper

@[expose] def frontier41 (b : ℕ) : List Frame :=
  frontier (choose41 b) 1 2 (start41 b)

@[expose] def terminal41 (b : ℕ) (s : Frame) : Bool :=
  lastSlotCheck (choose41 b) (fun _ => false) 2 s.1 (frameLower s) (frameUpper s) s.2.2.2

/-- An intermediate table checked against the frontier can certify several
second prime bases in one finite calculation. -/
theorem checked_cases_41 {bs : List ℕ} {rows : List (ℕ × List Frame)} {b : ℕ}
    (hb : b∈bs) (he : bs.map (fun p => (p,frontier41 p)) = rows)
    (hg : bs.all (fun p => frontierGuards (choose41 p) 1 2 (start41 p)))
    (ht : rows.all (fun row => row.2.all (terminal41 row.1))) :
    prefixCheck (choose41 b) b 3 [41,b] prefixLower prefixUpper := by
  have hm : (b,frontier41 b) ∈ rows := he ▸ List.mem_map.mpr ⟨b,hb,rfl⟩
  have hrow := List.all_eq_true.mp ht _ hm
  have hspec : terminal41 b = frameCheck (choose41 b) (fun _ => false) 2 := by
    funext s
    exact lastSlotCheck_eq _ _ 2 _ _ _ _
  change (frontier41 b).all (terminal41 b) = true at hrow
  rw [hspec] at hrow
  rw [prefixCheck_eq]
  exact frontier_certificate (List.all_eq_true.mp hg b hb) (Eq.refl (frontier41 b)) hrow

/-- Every member of a certified table is excluded as the second free prime. -/
theorem no_pair_41 {u P b : ℕ} {xs : List ℕ} (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hlen : xs.length=3) (hc : prefixCheck (choose41 b) b 3 [41,b] prefixLower prefixUpper) :
    freeBases u P ≠ 41::b::xs := by
  intro hfree
  apply two_prime_exclusion (scale:=scale41 b) (trials:=trials41) hu hsq h hs hP hbig hfree hlen
    (by decide) (by decide) hc

end OddPerfect.FiveThirds.EightTerminal
