module

public import OddPerfect.FiveThirdsEightPairChecks
import Mathlib.Tactic.Primality

/-!
# Forbidden outputs at the second free primes 83 and 89 above 41

BRANCH_MAP: A1.
Closure: the forbidden divisor-sum primes remove all exponent splits in
these two cases, so each remaining base needs only one interval.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal
open SpoofBox

@[expose] def focusedTrials41 (b : ℕ) : List ℕ :=
  if b=83 then [5,11,23,29,31,43,48037081]
  else [5,11,23,29,43,691,502628805631,52753304641]

@[expose] def focused41 (b p : ℕ) := picks (focusedTrials41 b) 1 p

private theorem prime48037081 : Nat.Prime 48037081 := by
  primality (cert := .witnesses [
    .lucas { root := 17, primeFactors := [2, 3, 5, 7, 13, 53, 83] }])

private theorem prime502628805631 : Nat.Prime 502628805631 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 89, 373, 8011] },
    .lucas { root := 14, primeFactors := [2, 3, 5, 89] }])

private theorem prime52753304641 : Nat.Prime 52753304641 := by
  primality (cert := .witnesses [
    .lucas { root := 19, primeFactors := [2, 3, 5, 89, 479, 1289] },
    .lucas { root := 6, primeFactors := [2, 7, 23] }])

private theorem focused_trials_valid (b : ℕ) :
    ∀ q ∈ focusedTrials41 b, q.Prime ∧ q≠13 ∧ q≠61 ∧ (q<41 ∨ q%3=1) := by
  unfold focusedTrials41
  split
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨by first | exact prime48037081 | exact prime502628805631 | exact prime52753304641 | norm_num, by decide⟩
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨by first | exact prime48037081 | exact prime502628805631 | exact prime52753304641 | norm_num, by decide⟩

theorem no_focused_pair_41 {u P b : ℕ} {xs : List ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀q∈u.primeFactors, q%3=2) (hP : P∈u.primeFactors)
    (hbig : 10^31<P) (hlen : xs.length=3)
    (hc : prefixCheck (focused41 b) b 3 [41,b] prefixLower prefixUpper) :
    freeBases u P ≠ 41::b::xs := by
  intro hfree
  exact two_prime_exclusion (trials:=focusedTrials41 b) (scale:=fun _ => 1)
    hu hsq h hs hP hbig hfree hlen (by decide) (focused_trials_valid b) hc

end OddPerfect.FiveThirds.EightTerminal
