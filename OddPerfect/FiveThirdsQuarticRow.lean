module

public import OddPerfect.FiveThirdsQuarticCheck
public import OddPerfect.FiveThirdsQuarticBounds
public import OddPerfect.FiveThirdsQuarticWitness

/-!
# Excluding a fourth prime by its quartic certificate

BRANCH_MAP: ROOT (five-thirds).
Closure: The rational gap rules out exponents above four at x. A verified
quartic certificate excludes the remaining exponent.
-/

public section

namespace OddPerfect.FiveThirds

open Finset

/-- Compute all rational coefficients and integer endpoints from the fourth prime. -/
@[expose] def quarticParametersAt (u eu : ℕ) : QuarticParameters :=
  let c := quarticLowerRatio u eu
  let d := quarticUpperRatio u
  let v := gapYMax u
  ⟨c.num.toNat,c.den,d.num.toNat,d.den,gapXMin u,min 24999999999 v,v⟩

/-- A witness's arithmetic band must agree with the bounds derived from the actual support. -/
theorem quartic_row_impossible {t u x y p eu : ℕ} {w : QuarticWitness}
    (ht : t ≠ 0) (hsq : IsSquare t) (h : ResidualBalance t)
    (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231<u) (huR : u≠21491) (hux : u<x) (hxy : x<y) (hyp : y<p)
    (hx : 5000000000≤x) (hx' : x<25000000000) (hfu : eu≤t.factorization u)
    (hex : t.factorization x=4) (hwu : w.u=u) (pars : w.params=quarticParametersAt u eu)
    (test : w.check=true) : False := by
  obtain ⟨um,xl,yv,hp,_⟩ := gap_row_inputs ht hsq h hs hsupp hu huR hux hxy hyp hx hx'
  obtain ⟨humin,_,hup,_⟩ := mem_prefixCandidates_iff.mp um
  have xm : x ∈ t.primeFactors := by simp [hsupp]
  have xodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors xm).odd_of_ne_two (by omega))
  have x3 := hs x xm
  obtain ⟨c0,d0,hlo,hhi⟩ := quartic_index_band ht hsq h hs hsupp hu huR hux hxy hyp hx hx' hfu hex
  rw [←quartic_ratio_eq c0] at hlo
  rw [←quartic_ratio_eq d0] at hhi
  unfold QuarticWitness.check at test
  dsimp only at test
  rw [hwu,pars] at test
  exact quarticCheck_sound test humin hup (Rat.den_pos _) (Rat.den_pos _) (by omega) hxy xl
    (le_min (by omega) (hxy.le.trans yv)) ((min_le_left _ _).trans (by decide)) yv (by omega) hlo hhi
    (prefix_quartic_shape ht h hs hsupp hex hxy hx' hp)

end OddPerfect.FiveThirds
