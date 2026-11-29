module

public import OddPerfect.FiveThirdsQuarticTightRow
public import OddPerfect.FiveThirdsQuarticCertificates.Batch01
public import OddPerfect.FiveThirdsQuarticCertificates.Batch02
public import OddPerfect.FiveThirdsQuarticCertificates.Tight03
public import OddPerfect.FiveThirdsQuarticCertificates.Tight04
public import OddPerfect.FiveThirdsQuarticCertificates.Tight05
public import OddPerfect.FiveThirdsQuarticCertificates.Tight06
public import OddPerfect.FiveThirdsQuarticCertificates.Tight07
public import OddPerfect.FiveThirdsQuarticCertificates.Tight08
public import OddPerfect.FiveThirdsQuarticCertificates.Tight09
public import OddPerfect.FiveThirdsQuarticCertificates.Tight10
public import OddPerfect.FiveThirdsQuarticCertificates.Tight11
public import OddPerfect.FiveThirdsQuarticCertificates.Tight12
public import OddPerfect.FiveThirdsQuarticCertificates.Tight13
public import OddPerfect.FiveThirdsQuarticCertificates.Tight14
public import OddPerfect.FiveThirdsQuarticCertificates.Tight15

/-!
# Nonexistence in the ordered recurring nine-prime interval

BRANCH_MAP: ROOT (five-thirds).
Closure: The kernel checks the quartic certificates for every fourth prime
surviving the gap test. Each tighter certificate also certifies its gap threshold.
-/

public section
namespace OddPerfect.FiveThirds
open Finset QuarticCertificates

@[expose] def remainingQuarticWitnesses : List QuarticWitness :=
  batch01 ++ batch02

@[expose] def remainingTightQuarticWitnesses : List TightQuarticWitness :=
  tight03 ++ tight04 ++ tight05 ++ tight06 ++ tight07 ++ tight08 ++ tight09 ++
  tight10 ++ tight11 ++ tight12 ++ tight13 ++ tight14 ++ tight15

private theorem remaining_passed : remainingQuarticWitnesses.all QuarticWitness.check = true := by
  simp only [remainingQuarticWitnesses, List.all_append, batch01_checked, batch02_checked,
    Bool.true_and]

private theorem remaining_tight_passed :
    remainingTightQuarticWitnesses.all TightQuarticWitness.check = true := by
  simp only [remainingTightQuarticWitnesses, List.all_append,
    tight03_checked, tight04_checked, tight05_checked, tight06_checked, tight07_checked,
    tight08_checked, tight09_checked, tight10_checked, tight11_checked, tight12_checked,
    tight13_checked, tight14_checked, tight15_checked, Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem remaining_parameters_checked :
    remainingQuarticWitnesses.all (fun w => quarticParametersMatch w.params
      (quarticParametersAt w.u 10)) = true := by
  decide +kernel

@[expose] def quarticTightRowInputsMatch (w : TightQuarticWitness) : Bool :=
  quarticParametersMatch w.row.params (quarticTightParametersAt w.row.u w.threshold) &&
  gapRowCheckUpTo w.row.u 10 4 w.threshold

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem remaining_tight_inputs_checked :
    remainingTightQuarticWitnesses.all quarticTightRowInputsMatch = true := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem remaining_covered :
    quarticSurvivors \ ((remainingQuarticWitnesses.map QuarticWitness.u).toFinset ∪
      (remainingTightQuarticWitnesses.map (fun w => w.row.u)).toFinset) = ∅ := by
  decide +kernel

/-- An integer with this ordered residual prime support and third-largest prime
in the stated interval cannot be perfect. -/
theorem recurring_prefix_not_perfect {t u x y p : ℕ}
    (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231<u) (huR : u≠21491) (hux : u<x) (hxy : x<y) (hyp : y<p)
    (hx : 5000000000≤x) (hx' : x<25000000000) :
    ¬(5*(3^2*13^2*(61^4*t))).Perfect := by
  intro hperfect
  have um := recurring_quartic_reduction_of_perfect hperfect hs hsupp hu huR hux hxy hyp hx hx'
  have required : u ∈ (remainingQuarticWitnesses.map QuarticWitness.u).toFinset ∪
      (remainingTightQuarticWitnesses.map (fun w => w.row.u)).toFinset := by
    by_contra hn
    have impossible := Finset.mem_sdiff.mpr ⟨um, hn⟩
    rw [remaining_covered] at impossible
    exact Finset.notMem_empty u impossible
  rcases Finset.mem_union.mp required with baseline | tight
  · obtain ⟨w, hw, hwu⟩ := List.mem_map.mp (List.mem_toFinset.mp baseline)
    have pars := quarticParametersMatch_eq (List.all_eq_true.mp remaining_parameters_checked w hw)
    rw [hwu] at pars
    exact recurring_witness_impossible_of_perfect hperfect hs hsupp hu huR hux hxy hyp hx hx'
      hwu pars (List.all_eq_true.mp remaining_passed w hw)
  · obtain ⟨w, hw, hwu⟩ := List.mem_map.mp (List.mem_toFinset.mp tight)
    have hi := List.all_eq_true.mp remaining_tight_inputs_checked w hw
    unfold quarticTightRowInputsMatch at hi
    obtain ⟨pars, threshold⟩ := Bool.and_eq_true_iff.mp hi
    have eqp := quarticParametersMatch_eq pars
    change w.row.u = u at hwu
    rw [hwu] at eqp threshold
    exact recurring_tight_witness_impossible_of_perfect hperfect hs hsupp hu huR hux hxy hyp hx hx'
      hwu eqp threshold (List.all_eq_true.mp remaining_tight_passed w hw)

end OddPerfect.FiveThirds
