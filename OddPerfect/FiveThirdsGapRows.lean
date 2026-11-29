module

public import OddPerfect.FiveThirdsGapInputs
public import OddPerfect.FiveThirdsGapFloors
public import OddPerfect.FiveThirdsRecurringLarge

/-!
# Enforcing the certified rational gap in each fourth-prime row

BRANCH_MAP: ROOT (five-thirds).
Closure: A true row test and the branch assumptions contradict the integer
index gap for every possible completion with the tested exponent floor at x.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- Test the reduced index gap under an explicit upper bound for y. -/
@[expose] def gapRowCheckUpTo (u eu e v : ℕ) : Bool :=
  let K := gapRatio u
  let a := K.num.toNat
  let b := K.den
  let g := gapCorrection u eu
  let l := gapXMin u
  decide (0 ≤ K.num ∧ a%2=0 ∧ b%2=1 ∧ a%3=b%3 ∧ 0≤g ∧ g≤1 ∧
    (b : ℚ)*primeAbundancyLimit l^2*prefixGapError g gapTopLimit l (min 25000000000 v) v e < 3)

/-- Use the full upper bound for y from the row. -/
@[expose] def gapRowCheckAt (u eu e : ℕ) : Bool := gapRowCheckUpTo u eu e (gapYMax u)

/-- All actual rows have the stated box and exponent floors. These bounds also
apply when the exponent at x is exactly four. -/
theorem gap_row_inputs {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u<x) (hxy : x<y) (hyp : y<p)
    (hx : 5000000000 ≤ x) (hx' : x<25000000000) :
    u ∈ prefixCandidates ∧ gapXMin u ≤ x ∧ y ≤ gapYMax u ∧ 10^85 < p ∧
    (∀ eu ≤ t.factorization u, ∀ e ≤ t.factorization x,
      gapCorrection u eu * primeAbundancyLimit x * primeAbundancyLimit y *
        (1-1/(x:ℚ)^(e+1)) * (1-1/(y:ℚ)^5) ≤ gapRatio u ∧
      gapRatio u ≤ primeAbundancyLimit x * primeAbundancyLimit y * gapTopLimit) := by
  have ⟨um,yhi,_,_⟩ := recurring_prefix_exponent_and_bounds ht hsq h hs hsupp hu huR hux hxy hyp hx hx'
  obtain ⟨ulo,uhi,_,_⟩ := mem_prefixCandidates_iff.mp um
  have xlo := (prefix_crossing_and_second_prime_lt ht hsq h hs hsupp ulo uhi hux hxy hyp).1
  have pbig : 10^85 < p := (by decide +kernel : 10^85 < 10^158).trans
    (recurring_prefix_large_prime ht hsq h hs hsupp hu huR hux hxy hyp hx hx')
  have small (q : ℕ) (hq : q ∈ t.primeFactors) (hq' : q < 1386660) :
      q ∈ ({131,21491,29,251,5231} : Finset ℕ) := by
    rw [hsupp] at hq; simp only [mem_insert,mem_singleton] at hq ⊢; omega
  obtain ⟨d29,d251⟩ := prefix_fixed_exponent_floors ht hsq h hs small (by simp [hsupp]) (by simp [hsupp])
  obtain ⟨d131,dR⟩ := residual_forced_exponent_bounds ht hsq h hs
  have floor4 {z : ℕ} (hz : z ∈ t.primeFactors) : 4 ≤ t.factorization z := by
    have pr := Nat.prime_of_mem_primeFactors hz
    have he := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq z pr)
    have hpos := pr.factorization_pos_of_dvd ht (Nat.dvd_of_mem_primeFactors hz)
    have h3 := three_not_dvd_residual_length ht h hs hz
    omega
  have xm : x ∈ t.primeFactors := by simp [hsupp]
  have xu := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors xm).odd_of_ne_two (by omega))
  have x3 := hs x xm
  have y4 := floor4 (by simp [hsupp] : y ∈ t.primeFactors)
  have ⟨d5231,du⟩ := prefix_gap_floors ht hsq h hs hsupp ulo uhi hx hxy yhi pbig
  have index {a b : ℕ} (ha : a ≤ t.factorization u) (hb : b ≤ t.factorization x) :=
    gap_index_bounds ht h hsupp ulo hux hxy hyp pbig.le d131 dR d29 d251 d5231 ha hb y4
  have box := gap_box hx xlo (by omega) hxy yhi (index du (floor4 xm)).2
  exact ⟨um,box.1,box.2,pbig,fun _ hfu _ he => index hfu he⟩

/-- If the numerical test passes up to v, no completion with y at most v realizes the row. -/
theorem gap_row_impossible_up_to {t u x y p eu e v : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u<x) (hxy : x<y) (hyp : y<p)
    (hx : 5000000000 ≤ x) (hx' : x<25000000000) (hfloor : e ≤ t.factorization x)
    (hfu : eu ≤ t.factorization u) (yv : y ≤ v) (check : gapRowCheckUpTo u eu e v = true) : False := by
  obtain ⟨_,xl,_,_,hh⟩ := gap_row_inputs ht hsq h hs hsupp hu huR hux hxy hyp hx hx'
  obtain ⟨low,high⟩ := hh eu hfu e hfloor
  unfold gapRowCheckUpTo at check
  obtain ⟨han,ha,hb,h3,hg,hg1,herr⟩ := of_decide_eq_true check
  have hfrac : (((gapRatio u).num.toNat : ℕ) : ℚ)/(gapRatio u).den = gapRatio u := by
    rw [←Int.cast_natCast, Int.toNat_of_nonneg han,Rat.num_div_den]
  rw [←hfrac] at low high
  have mod6 {z : ℕ} (hz : z ∈ t.primeFactors) (hlarge : 3 ≤ z) : z%6=5 := by
    have h1 := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hz).odd_of_ne_two (by omega)); have h2 := hs z hz; omega
  apply prefix_gap_exclusion ha hb h3 (mod6 (z:=x) (by simp [hsupp]) (by omega)) (mod6 (z:=y) (by simp [hsupp]) (by omega))
    _ xl (le_min (by omega) (hxy.le.trans yv)) hxy.le yv hg hg1 (by decide +kernel) low high herr
  simp only [gapXMin]; omega

/-- A fourth prime passing the exclusion test is impossible under the tested floor. -/
theorem gap_row_impossible_at {t u x y p eu e : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5231 < u) (huR : u ≠ 21491) (hux : u<x) (hxy : x<y) (hyp : y<p)
    (hx : 5000000000 ≤ x) (hx' : x<25000000000) (hfloor : e ≤ t.factorization x)
    (hfu : eu ≤ t.factorization u) (check : gapRowCheckAt u eu e = true) : False := by
  have yv := (gap_row_inputs ht hsq h hs hsupp hu huR hux hxy hyp hx hx').2.2.1
  exact gap_row_impossible_up_to ht hsq h hs hsupp hu huR hux hxy hyp hx hx' hfloor hfu yv check

end OddPerfect.FiveThirds
