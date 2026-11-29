module

public import OddPerfect.FiveThirdsEightPairTable
public import OddPerfect.FiveThirdsIntervalAutomatic
import Mathlib.Tactic.NormNum.Prime

/-!
# Exponents in the four remaining second-prime cases above 53

BRANCH_MAP: A1.
Closure: use forbidden divisor-sum outputs at the sensitive primes to
reduce each fixed leading pair to a small table of exponent intervals.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox IntervalCheck

@[expose] def trialsAt53 : List ℕ :=
  [5,7,11,17,19,23,29,31,37,41,43,47,211,571,691,4201,48037081]

@[expose] def localScale53 (b p : ℕ) : ℕ :=
  if b=89 && p=89 then p^8 else if b=71 && p=173 then p^6 else 1

@[expose] def chooseAt53 (b p : ℕ) := picks trialsAt53 (localScale53 b p) p

private theorem trials_valid : ∀ q∈trialsAt53, q.Prime ∧ q≠13 ∧ q≠61 ∧ (q<53 ∨ q%3=1) := by
  intro q hq
  simp only [trialsAt53,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num

@[expose] def fastPair53 (b : ℕ) (s : Frame) : Bool :=
  automaticCheck (chooseAt53 b) (fun _ => false) 2 s.1 (frameLower s) (frameUpper s) s.2.2.2

/-- A stored third-prime table and its interval checks exclude the fixed pair. -/
theorem checked53_pair {b : ℕ} {states : List Frame}
    (he : pairFrontier chooseAt53 53 b = states)
    (hg : automaticGuards (chooseAt53 b) 1 2 (pairStart chooseAt53 53 b))
    (ht : states.all (fastPair53 b)) :
    prefixCheck (chooseAt53 b) b 3 [53,b] prefixLower prefixUpper := by
  have eq : fastPair53 b = frameCheck (chooseAt53 b) (fun _ => false) 2 := by
    funext s
    exact automaticCheck_eq _ _ 2 _ _ _ _
  rw [eq] at ht
  rw [automaticGuards_eq] at hg
  rw [prefixCheck_eq]
  exact frontier_certificate hg he ht

theorem no_pair_53 {u P b : ℕ} {xs : List ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀q∈u.primeFactors, q%3=2) (hP : P∈u.primeFactors)
    (hbig : 10^31<P) (hlen : xs.length=3)
    (hc : prefixCheck (chooseAt53 b) b 3 [53,b] prefixLower prefixUpper) :
    freeBases u P ≠ 53::b::xs := by
  intro hfree
  exact two_prime_exclusion (trials:=trialsAt53) (scale:=localScale53 b)
    hu hsq h hs hP hbig hfree hlen (by decide) trials_valid hc

end OddPerfect.FiveThirds.EightTerminal
