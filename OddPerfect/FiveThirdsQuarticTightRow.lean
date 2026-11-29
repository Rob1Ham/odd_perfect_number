module

public import OddPerfect.FiveThirdsQuarticReduction
public import OddPerfect.FiveThirdsQuarticTightCheck
public import OddPerfect.FiveThirdsQuarticTightBounds

/-!
# Applying a smaller quartic certificate to the perfect-number branch

BRANCH_MAP: ROOT (five-thirds).
Closure: The checked gap threshold places both unknown primes in the tighter
box. The cofactor coverage and both endpoint checks then exclude a full row.
-/

public section

namespace OddPerfect.FiveThirds

@[expose] def quarticTightParametersAt (u T : ℕ) : QuarticParameters :=
  {quarticParametersAt u 10 with high := quarticTightZ u T}

/-- A tighter certificate contradicts perfectness once its threshold, its exact
parameters, and its exhaustive cofactor tests have all been checked. -/
theorem recurring_tight_witness_impossible_of_perfect {t u x y p : ℕ} {w : TightQuarticWitness}
    (hperfect : (5*(3^2*13^2*(61^4*t))).Perfect)
    (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231<u) (huR : u≠21491) (hux : u<x) (hxy : x<y) (hyp : y<p)
    (hx : 5000000000≤x) (hx' : x<25000000000)
    (hwu : w.row.u=u) (pars : w.row.params=quarticTightParametersAt u w.threshold)
    (threshold : gapRowCheckUpTo u 10 4 w.threshold=true) (pass : w.check=true) : False := by
  obtain ⟨_,hfu,hex⟩ := recurring_gap_reduction_of_perfect hperfect hs hsupp hu huR hux hxy hyp hx hx'
  obtain ⟨ht,hsq,h⟩ := recurring_prefix_residual_data hperfect hsupp hu hux hxy hyp
  obtain ⟨um,xl,yv,hp,_⟩ := gap_row_inputs ht hsq h hs hsupp hu huR hux hxy hyp hx hx'
  obtain ⟨umin,_,up,_⟩ := mem_prefixCandidates_iff.mp um
  obtain ⟨ylo,zhi⟩ := quartic_tight_box ht hsq h hs hsupp hu huR hux hxy hyp hx hx' hfu hex threshold
  have zcap : quarticTightZ u w.threshold ≤ 25000000000 := by
    unfold quarticTightZ
    dsimp only
    split <;> omega
  have ypos : 0 < quarticYMin u w.threshold := by unfold quarticYMin; omega
  have xm : x ∈ t.primeFactors := by simp [hsupp]
  have xodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors xm).odd_of_ne_two (by omega))
  have x3 := hs x xm
  obtain ⟨c0,d0,lo,hi⟩ := quartic_index_band ht hsq h hs hsupp hu huR hux hxy hyp hx hx' hfu hex
  rw [←quartic_ratio_eq c0] at lo
  rw [←quartic_ratio_eq d0] at hi
  unfold TightQuarticWitness.check at pass
  dsimp only at pass
  rw [hwu,pars] at pass
  exact quarticCheckTight_sound pass umin up (Rat.den_pos _) (Rat.den_pos _) (by omega) hxy xl zhi zcap
    yv ylo ypos (by omega) lo hi (prefix_quartic_shape ht h hs hsupp hex hxy hx' hp)

end OddPerfect.FiveThirds
