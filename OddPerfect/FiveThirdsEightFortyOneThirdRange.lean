module

public import OddPerfect.FiveThirdsEightPairRange
public import OddPerfect.FiveThirdsEightFortyOneParameters
public import OddPerfect.FiveThirdsIntervalAutomatic
import Mathlib.Tactic.NormNum.Prime

/-!
# A third-prime cutoff above the pair 41 and 71

BRANCH_MAP: A1.
Closure: the residual product intervals exclude all five-prime free lists
starting at 41 and 71 when the three following bases are at least 7000.
-/

public section
namespace OddPerfect.FiveThirds.EightTerminal

private def pick (p : ℕ) := picks trials41 1 p
private def start := prefixFrames pick 6999 [41,71] prefixLower prefixUpper

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem checked_tail : prefixCheck (fun p => picks trials41 1 p)
    6999 3 [41,71] prefixLower prefixUpper := by
  rw [prefixCheck_eq]
  have hg : IntervalCheck.automaticGuards pick 1 2 start := by decide +kernel
  have ht : (IntervalCheck.frontier pick 1 2 start).all (fun s =>
      IntervalCheck.automaticCheck pick (fun _ => false) 2 s.1 (IntervalCheck.frameLower s)
        (IntervalCheck.frameUpper s) s.2.2.2) := by decide +kernel
  have eq : (fun (s : IntervalCheck.Frame) => IntervalCheck.automaticCheck pick (fun _ => false)
      2 s.1 (IntervalCheck.frameLower s) (IntervalCheck.frameUpper s) s.2.2.2) =
      IntervalCheck.frameCheck pick (fun _ => false) 2 := funext fun _ =>
    IntervalCheck.automaticCheck_eq _ _ 2 _ _ _ _
  rw [eq] at ht
  rw [IntervalCheck.automaticGuards_eq] at hg
  exact IntervalCheck.frontier_certificate (pick:=pick) (keep:=fun _ => false)
    (depth:=1) (n:=2) (ss:=start) (stored:=IntervalCheck.frontier pick 1 2 start) hg rfl ht

/-- A list beginning at 41 and 71 has another free prime less than 7000. -/
theorem forty_one_seventy_one_third_below_7000 {u P : ℕ} {xs : List ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hf : freeBases u P=41::71::xs) (hlen : xs.length=3) : ∃ p∈xs, p<7000 := by
  by_contra! hn
  exact two_prime_exclusion_after (last:=6999) (scale:=fun _ => 1) (trials:=trials41)
    hu hsq h hs hP hbig hf hlen (by decide) (by decide +kernel)
    (fun p hp => hn p hp) checked_tail

/-- The third free prime lies in the interval from 2531 to 6999,
inclusive, whenever the first two are 41 and 71. -/
theorem forty_one_seventy_one_third_range {u P c d x : ℕ}
    (hu : u≠0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P∈u.primeFactors) (hbig : 10^31<P)
    (hf : freeBases u P=[41,71,c,d,x]) : 2531≤c ∧ c<7000 := by
  have adm := freeBases_admissible (P:=P) hu hsq h hs
  have cm : c∈freeBases u P := by simp [hf]
  refine ⟨?_,?_⟩
  · by_contra! hc
    have h6 := (adm c cm).2.2.1
    have composite₁ : c≠2519 := fun h => (by norm_num : ¬Nat.Prime 2519) (h ▸ (adm c cm).2.1)
    have composite₂ : c≠2525 := fun h => (by norm_num : ¬Nat.Prime 2525) (h ▸ (adm c cm).2.1)
    have hc' : c≤2515 := by omega
    let f := fun p => componentAbundancy p (u.factorization p)
    have low {p : ℕ} (hp : p∈freeBases u P) : componentAbundancy p 4≤f p :=
      (componentAbundancy_strictMono (adm p hp).2.1.pos).monotone (adm p hp).2.2.2.2.2.1
    have cm' := (componentAbundancy_antitone (adm c cm).2.1.pos hc' 4).trans (low cm)
    have fp (p : ℕ) : 1≤f p := one_le_componentAbundancy _ _
    have fn (p : ℕ) : 0≤f p := zero_le_one.trans (fp p)
    have h0 (p e : ℕ) : 0≤componentAbundancy p e := zero_le_one.trans (one_le_componentAbundancy _ _)
    have tail := le_mul_of_one_le_right (fn c) (one_le_mul_of_one_le_of_one_le (fp d) (fp x))
    have next := mul_le_mul (low (by simp [hf] : 71∈freeBases u P)) (cm'.trans tail)
      (h0 2515 4) (fn 71)
    have front := mul_le_mul (low (by simp [hf] : 41∈freeBases u P)) next
      (mul_nonneg (h0 71 4) (h0 2515 4)) (fn 41)
    obtain ⟨bound,_⟩ := freeBases_product_bounds hu hsq h hs hP (by decide) hbig
    change _ * ((freeBases u P).map f).prod < _ at bound
    rw [hf] at bound
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at bound
    have impossible := (mul_le_mul_of_nonneg_left front (mul_nonneg (h0 131 10) (h0 21491 28))).trans_lt bound
    exact (by decide +kernel : ¬(componentAbundancy 131 10 * componentAbundancy 21491 28 *
      (componentAbundancy 41 4 * (componentAbundancy 71 4 * componentAbundancy 2515 4)) <
      (2950753/2815321:ℚ))) impossible
  · obtain ⟨p,hp,hlt⟩ := forty_one_seventy_one_third_below_7000
      (xs:=[c,d,x]) hu hsq h hs hP hbig hf rfl
    have sorted := freeBases_sorted u P
    rw [hf,List.pairwise_cons,List.pairwise_cons,List.pairwise_cons] at sorted
    rcases List.mem_cons.mp hp with rfl|hp'
    · exact hlt
    · exact (sorted.2.2.1 p hp').trans hlt

end OddPerfect.FiveThirds.EightTerminal
