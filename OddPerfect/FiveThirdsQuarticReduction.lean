module

public import OddPerfect.FiveThirdsGapReduction
public import OddPerfect.FiveThirdsQuarticRow
public import OddPerfect.FiveThirdsQuarticCertificates.First

/-!
# Excluding fourth primes with complete quartic witnesses

BRANCH_MAP: ROOT (five-thirds).
Closure: For each listed fourth prime the kernel checks every possible cofactor,
and checks that the certificate uses the index bounds derived from perfectness.
-/

public section

namespace OddPerfect.FiveThirds

open Finset QuarticCertificates

/-- Compare the seven actual integer parameters, including both rational denominators. -/
@[expose] def quarticParametersMatch (a b : QuarticParameters) : Bool :=
  decide (a.cN=b.cN ∧ a.cD=b.cD ∧ a.dN=b.dN ∧ a.dD=b.dD ∧
    a.low=b.low ∧ a.high=b.high ∧ a.ymax=b.ymax)

theorem quarticParametersMatch_eq {a b : QuarticParameters} (h : quarticParametersMatch a b=true) : a=b := by
  cases a
  cases b
  simpa [quarticParametersMatch] using h

@[expose] def checkedQuarticRows : List QuarticWitness := [row5794133]

private theorem passed : checkedQuarticRows.all QuarticWitness.check = true := by
  simp only [checkedQuarticRows,List.all_cons,List.all_nil,row5794133_checked,Bool.true_and]

set_option maxRecDepth 50000 in
private theorem parameters_checked :
    checkedQuarticRows.all (fun w => quarticParametersMatch w.params (quarticParametersAt w.u 10)) = true := by
  decide +kernel

/-- The fourth primes remaining after the gap and completed quartic checks. -/
@[expose] def quarticSurvivors : Finset ℕ :=
  gapSurvivors \ (checkedQuarticRows.map QuarticWitness.u).toFinset

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem quarticSurvivors_card : quarticSurvivors.card = 180 := by
  have hm : 5794133 ∈ prefixCandidates := by
    unfold prefixCandidates
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨0,by decide,rfl⟩,by decide +kernel⟩
  have hr : 5794133 ∈ gapSurvivors := Finset.mem_filter.mpr ⟨hm,by decide +kernel⟩
  have hu : row5794133.u=5794133 := rfl
  have he : quarticSurvivors=gapSurvivors.erase 5794133 := by
    simp [quarticSurvivors,checkedQuarticRows,hu,Finset.sdiff_singleton_eq_erase]
  rw [he,Finset.card_erase_of_mem hr,gapSurvivors_card]

/-- A checked witness with the correct parameters contradicts perfectness for its fourth prime. -/
theorem recurring_witness_impossible_of_perfect {t u x y p : ℕ} {w : QuarticWitness}
    (hperfect : (5*(3^2*13^2*(61^4*t))).Perfect)
    (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231<u) (huR : u≠21491) (hux : u<x) (hxy : x<y) (hyp : y<p)
    (hx : 5000000000≤x) (hx' : x<25000000000) (hwu : w.u=u)
    (pars : w.params=quarticParametersAt u 10) (pass : w.check=true) : False := by
  obtain ⟨_,hfu,hex⟩ := recurring_gap_reduction_of_perfect hperfect hs hsupp hu huR hux hxy hyp hx hx'
  obtain ⟨ht,hsq,h⟩ := recurring_prefix_residual_data hperfect hsupp hu hux hxy hyp
  exact quartic_row_impossible ht hsq h hs hsupp hu huR hux hxy hyp hx hx' hfu hex hwu pars pass

/-- Only fourth primes outside the certified quartic rows can realize this support. -/
theorem recurring_quartic_reduction_of_perfect {t u x y p : ℕ}
    (hperfect : (5*(3^2*13^2*(61^4*t))).Perfect)
    (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231<u) (huR : u≠21491) (hux : u<x) (hxy : x<y) (hyp : y<p)
    (hx : 5000000000≤x) (hx' : x<25000000000) : u ∈ quarticSurvivors := by
  obtain ⟨um,_,_⟩ := recurring_gap_reduction_of_perfect hperfect hs hsupp hu huR hux hxy hyp hx hx'
  refine Finset.mem_sdiff.mpr ⟨um,?_⟩
  intro hm
  obtain ⟨w,hw,hwu⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hp := quarticParametersMatch_eq (List.all_eq_true.mp parameters_checked w hw)
  rw [hwu] at hp
  exact recurring_witness_impossible_of_perfect hperfect hs hsupp hu huR hux hxy hyp hx hx' hwu
    hp (List.all_eq_true.mp passed w hw)

end OddPerfect.FiveThirds
