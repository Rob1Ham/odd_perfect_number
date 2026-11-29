module

public import OddPerfect.FiveThirdsTwentyNineFinite
public import OddPerfect.FiveThirdsEightFortyOneParameters
public import OddPerfect.FiveThirdsFortySevenPairs
public import OddPerfect.FiveThirdsEightFiftyThree
import Mathlib.Tactic.NormNum.Prime

/-!
# Finite tests for the four small least primes

BRANCH_MAP: A1.
Closure: an eight-prime cofactor whose least free base is 29, 41, 47 or 53
requires failure of one of the explicit Boolean tests below.
-/
public section
namespace OddPerfect.FiveThirds.EightTerminal

@[expose] def trials47 (b : ℕ) : List ℕ :=
  if b=59 then [5,7,11,17,19,23,29,31,37,41,43,67,79,139,211,691,21961,4603327,134707,14050609,3571]
  else [11,29,43,134707,48037081]

@[expose] def scale47 (b p : ℕ) : ℕ :=
  if b=59 && p=1493 then p^6 else if b=83 && p=179 then 10^17 else 1

@[expose] def check41 (b : ℕ) : Bool :=
  prefixCheck (choose41 b) b 3 [41,b] prefixLower prefixUpper

@[expose] def check47 (b : ℕ) : Bool :=
  prefixCheck (fun p => picks (trials47 b) (scale47 b p) p) b 3 [47,b] prefixLower prefixUpper

/-- The rows for second prime 71 after 47 are already certified in the kernel. -/
@[expose] def fourMinimaCheck : Bool :=
  secondPrimes29.all pairCheck29 && [71,83,89,101,107].all check41 &&
  [59,83].all check47 && frontCheck trials53 (10^15) 53

set_option maxRecDepth 50000 in
private theorem valid47 {b : ℕ} (hb : b∈[59,83]) :
    ∀ q∈trials47 b, Nat.Prime q ∧ q≠13 ∧ q≠61 ∧ (q<47 ∨ q%3=1) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl
  · intro q hq
    simp [trials47] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · intro q hq
    simp [trials47] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num


/-- Any failure of the four-way exclusion must occur in a fixed Boolean test. -/
theorem four_minima_excluded_of_check {u P a b c d x : ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q∈u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hf : freeBases u P=[a,b,c,d,x]) (bc : b<c) (cd : c<d) (dx : d<x)
    (ha : a∈[29,41,47,53]) (hc : fourMinimaCheck=true) : False := by
  obtain ⟨⟨⟨t,u41⟩,u47⟩,u53⟩ := (by simpa only [fourMinimaCheck,Bool.and_eq_true] using hc)
  have opt := eight_second_prime_options hu hsq h hs hP hbig hf bc cd dx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact twenty_nine_excluded_of_finite_check hu hsq h hs hP hbig bc cd dx t hf
  · exact no_pair_41 (xs:=[c,d,x]) hu hsq h hs hP hbig rfl
      (List.all_eq_true.mp u41 b (opt.2.1 rfl)) hf
  · have bs := opt.2.2.1 rfl
    by_cases s71 : b=71
    · exact forty_seven_excludes_second hu hsq h hs hP hbig hf rfl (by simp [s71])
    have bs' : b∈[59,83] := by simpa [s71] using bs
    exact two_prime_exclusion (scale:=scale47 b) hu hsq h hs hP hbig hf rfl (by decide)
      (valid47 bs') (List.all_eq_true.mp u47 b bs')
  · exact front_excluded hu hsq h hs hP hbig hf rfl (by decide) (by decide) u53

end OddPerfect.FiveThirds.EightTerminal
