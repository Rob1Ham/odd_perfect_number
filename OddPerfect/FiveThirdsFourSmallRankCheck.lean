module

public import OddPerfect.FiveThirdsFourSlotSearch
import all OddPerfect.FiveThirdsFourSlotGrid

/-!
# A product bound for the first four free cofactor primes

BRANCH_MAP: A1.  Closure: a bound on the product of four small opening
labels limits the remaining exponent doublings on the eight-prime branch.
The first two bases use ordinary candidate lists. The third base is covered
by intervals, each with a single upper bound for the fourth base.
-/

public section
namespace OddPerfect.FiveThirds.FourSmallRank
open FourSlotGrid FourSlotSearch

@[expose] def rankBins (p : ℕ) : List (ℕ × ℕ) :=
  if p=23 then exponentBounds p [4] 6 else exponentBounds p [] 4

theorem rankBins_cover {p e : ℕ} (hp : 1 < p) (he : 4 ≤ e) (hr : e%6=0 ∨ e%6=4) :
    ∃ z ∈ rankBins p, val z.1 ≤ componentAbundancy p e ∧ componentAbundancy p e ≤ val z.2 := by
  unfold rankBins
  split
  · apply exponentBounds_cover hp
    simp only [List.mem_singleton]
    omega
  · exact exponentBounds_cover hp _ _ (.inr he)

@[expose] def firstBound (first lo : ℕ) := max first (up (61*lo) (65*D-61*lo))
@[expose] def nextCap (r hi : ℕ) := r*65*D/(65*D-61*hi)

/-- Every admissible base passes all three tests, including the fourth-power lower bound. -/
@[expose] def usable (lo x : ℕ) : Bool :=
  x%6 == 5 && sieve x && decide (61*times lo (lowH x 4) < 65*D)

/-- Skipping a bounded number of excluded integers can only relax the search. -/
@[expose] def advance (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | fuel+1, a => if usable lo a then a else advance lo fuel (a+1)

/-- Within [l,h], the entire third base is at most h and its index is at
most H(l). Split unsuccessful rectangles. Exhausted fuel rejects the bound. -/
@[expose] def rectangles (C m r hi : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, h =>
      let u := hiTimes hi (lim l)
      decide (1<l ∧ 61*u<65*D ∧ m*h*nextCap r u ≤ C)
  | f+1, l, h =>
      let u := hiTimes hi (lim l)
      if 1<l ∧ 61*u<65*D ∧ m*h*nextCap r u ≤ C then true else
        let mid := (l+h)/2
        rectangles C m r hi f l mid && rectangles C m r hi f (mid+1) h

@[expose] def bracket (lo hi : ℕ) (rows : Bool) : Bool :=
  if 65*D < 61*lo then true else if 65*D ≤ 61*hi then false else rows

/-- Check d initial bases by enumeration, then the next two by rectangles.
Exactly k bases remain after the two rectangle-bounded bases. -/
@[expose] def rankCheck (k C : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, m, first, lo, hi => bracket lo hi <|
      let a := advance lo 64 (firstBound first lo)
      let b := nextCap (k+2) hi
      decide (b<a) || rectangles C m (k+1) hi 17 a b
  | d+1, m, first, lo, hi => bracket lo hi <|
      (candidates (d+k+3) first lo hi).all fun p =>
        (rankBins p).all fun z =>
          rankCheck k C d (m*p) (p+1) (times lo z.1) (hiTimes hi z.2)

@[expose] def startLower := lowH 61 190
@[expose] def startUpper := hiTimes (lim 61) (lim (10^32))

end OddPerfect.FiveThirds.FourSmallRank
