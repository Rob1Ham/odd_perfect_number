module

public import OddPerfect.PerfectQuinticRoots
public import Mathlib.Algebra.MvPolynomial.PDeriv
import all OddPerfect.PerfectQuinticRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two affine charts of the fixed quintic

BRANCH_MAP: ROOT. Discharge the chart and smoothness inputs needed to apply
the public Faltings theorem to the fixed genus-two curve V²=4U⁵−3.

The results here are equations and equivalences on field-valued points, together
with calculations of their formal partial derivatives.
-/

public section
namespace OddPerfect

variable {K : Type*} [Field K]

/-- Points of the second affine chart, in coordinates t,w. -/
def quinticInfinityPoints (K : Type*) [Field K] : Set (K×K) :=
  {P | P.2^2=4*P.1-3*P.1^6}

/-- The overlap change of coordinates is the same formula in both directions. -/
def quinticChartChange (P : K×K) : K×K := (P.1⁻¹,P.2/P.1^3)

theorem quinticChartChange_twice (P : K×K) (hp : P.1≠0) :
    quinticChartChange (quinticChartChange P)=P := by
  obtain ⟨u,v⟩ := P
  dsimp only at hp
  apply Prod.ext
  · simp [quinticChartChange]
  · dsimp [quinticChartChange]
    field_simp [hp]

theorem quinticChartChange_affine {P : K×K} (h : P∈quinticAffinePoints K) (hp : P.1≠0) :
    quinticChartChange P∈quinticInfinityPoints K := by
  obtain ⟨u,v⟩ := P
  change v^2 = 4*u^5-3 at h
  change u≠0 at hp
  change (v/u^3)^2 = 4*u⁻¹-3*(u⁻¹)^6
  rw [div_pow,h]
  field_simp [hp]

theorem quinticChartChange_infinity {P : K×K} (h : P∈quinticInfinityPoints K) (hp : P.1≠0) :
    quinticChartChange P∈quinticAffinePoints K := by
  obtain ⟨t,w⟩ := P
  change w^2 = 4*t-3*t^6 at h
  change t≠0 at hp
  change (w/t^3)^2 = 4*(t⁻¹)^5-3
  rw [div_pow,h]
  field_simp [hp]

/-- Equivalence on the common open chart of field-valued points. -/
def quinticChartOverlap (K : Type*) [Field K] :
    {P : K×K // P∈quinticAffinePoints K ∧ P.1≠0} ≃
      {P : K×K // P∈quinticInfinityPoints K ∧ P.1≠0} where
  toFun P := ⟨quinticChartChange P.val,quinticChartChange_affine P.property.1 P.property.2,
    inv_ne_zero P.property.2⟩
  invFun P := ⟨quinticChartChange P.val,quinticChartChange_infinity P.property.1 P.property.2,
    inv_ne_zero P.property.2⟩
  left_inv P := Subtype.ext (quinticChartChange_twice P.val P.property.2)
  right_inv P := Subtype.ext (quinticChartChange_twice P.val P.property.2)

/-- The second chart has exactly the point (0,0) over t=0. -/
theorem quinticInfinityPoints_at_zero (w : K) : (0,w)∈quinticInfinityPoints K ↔ w=0 := by
  change w^2=4*0-3*0^6 ↔ _
  simp

/-- The chart equation as a polynomial in two variables. The first variable
has index false and the ordinate has index true. -/
noncomputable def quinticChartPolynomial (K : Type*) [Field K] (infinity : Bool) :
    MvPolynomial Bool K := open MvPolynomial in
  if infinity then X true^2 - C 4*X false + C 3*X false^6
  else X true^2 - C 4*X false^5 + C 3

/-- Formal partial derivatives of both chart equations. -/
theorem quinticChart_partials (u v : K) :
    let atPoint := MvPolynomial.eval (fun b : Bool => if b then v else u)
    let grad := fun b => (atPoint (MvPolynomial.pderiv false (quinticChartPolynomial K b)),
                          atPoint (MvPolynomial.pderiv true (quinticChartPolynomial K b)))
    grad false=(-20*u^4,2*v) ∧ grad true=(18*u^5-4,2*v) := by
  dsimp only
  constructor <;> apply Prod.ext <;>
    norm_num [quinticChartPolynomial,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X,Pi.single_apply] <;> ring

section Gradient
variable [CharZero K]

/-- At every point of the first chart, at least one chart derivative is nonzero. -/
theorem quinticAffine_gradient_ne {u v : K} (h : (u,v)∈quinticAffinePoints K) :
    (-20*u^4,2*v) ≠ (0,0) := by
  change v^2=4*u^5-3 at h
  intro hzero
  have hu := congrArg Prod.fst hzero
  have hv := congrArg Prod.snd hzero
  change -20*u^4=0 at hu
  change 2*v=0 at hv
  have vu : v=0 := (mul_eq_zero.mp hv).resolve_left (by norm_num)
  have uu : u=0 := (pow_eq_zero_iff (by decide : 4≠0)).mp
    ((mul_eq_zero.mp hu).resolve_left (by norm_num))
  rw [vu,uu] at h
  norm_num at h

/-- At every point of the second chart, including (0,0), at least one chart
derivative is nonzero. -/
theorem quinticInfinity_gradient_ne {t w : K} (h : (t,w)∈quinticInfinityPoints K) :
    (18*t^5-4,2*w) ≠ (0,0) := by
  change w^2=4*t-3*t^6 at h
  intro hzero
  have ht := congrArg Prod.fst hzero
  have hw := congrArg Prod.snd hzero
  change 18*t^5-4=0 at ht
  change 2*w=0 at hw
  have wz : w=0 := (mul_eq_zero.mp hw).resolve_left (by norm_num)
  rw [wz] at h
  have eq : t*(4-3*t^5)=0 := by linear_combination -h
  rcases mul_eq_zero.mp eq with rfl | ht'
  · norm_num at ht
  · have bad : (20:K)=0 := by linear_combination 6*ht'+ht
    exact (by norm_num : (20:K)≠0) bad

/-- The evaluated gradient of the actual bivariate defining polynomial is
nonzero on every field-valued point of its chart. -/
theorem quinticChart_gradient_ne (b : Bool) (u v : K)
    (h : if b then (u,v)∈quinticInfinityPoints K else (u,v)∈quinticAffinePoints K) :
    let atPoint := MvPolynomial.eval (fun i : Bool => if i then v else u)
    (atPoint (MvPolynomial.pderiv false (quinticChartPolynomial K b)),
      atPoint (MvPolynomial.pderiv true (quinticChartPolynomial K b))) ≠ (0,0) := by
  obtain ⟨first,second⟩ := quinticChart_partials u v
  cases b with
  | false => exact fun z => quinticAffine_gradient_ne h (first.symm.trans z)
  | true => exact fun z => quinticInfinity_gradient_ne h (second.symm.trans z)

end Gradient

/-- Four homogeneous quadrics in the coordinates [a:b:c:d:e]. -/
def quinticQuadrics (a b c d e : K) : Prop :=
  a*c=b^2 ∧ a*d=b*c ∧ b*d=c^2 ∧ e^2=4*c*d-3*a^2

/-- Multiplying a representative by a common scalar preserves all four
homogeneous equations. -/
theorem quinticQuadrics_scale {a b c d e : K} (h : quinticQuadrics a b c d e)
    (s : K) : quinticQuadrics (s*a) (s*b) (s*c) (s*d) (s*e) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  exact ⟨by linear_combination s^2*h₁,by linear_combination s^2*h₂,
    by linear_combination s^2*h₃,by linear_combination s^2*h₄⟩

/-- On a=1 the quadratic equations recover [1:u:u²:u³:v] and the quintic. -/
theorem quinticQuadrics_affine (b c d e : K) :
    quinticQuadrics 1 b c d e ↔ c=b^2 ∧ d=b^3 ∧ (b,e)∈quinticAffinePoints K := by
  change (1*c=b^2 ∧ 1*d=b*c ∧ b*d=c^2 ∧ e^2=4*c*d-3*1^2) ↔
    c=b^2 ∧ d=b^3 ∧ e^2=4*b^5-3
  constructor
  · rintro ⟨hc,hd,_,he⟩
    simp only [one_mul] at hc hd
    subst c
    have hd' : d=b^3 := by rw [hd]; ring
    exact ⟨rfl,hd',by rw [he,hd']; ring⟩
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨by ring,by ring,by ring,by rw [h]; ring⟩

/-- On d=1 the quadratic equations recover [t³:t²:t:1:w] and the second chart. -/
theorem quinticQuadrics_infinity (a b c e : K) :
    quinticQuadrics a b c 1 e ↔ a=c^3 ∧ b=c^2 ∧ (c,e)∈quinticInfinityPoints K := by
  change (a*c=b^2 ∧ a*1=b*c ∧ b*1=c^2 ∧ e^2=4*c*1-3*a^2) ↔
    a=c^3 ∧ b=c^2 ∧ e^2=4*c-3*c^6
  constructor
  · rintro ⟨_,ha,hb,he⟩
    simp only [mul_one] at ha hb
    subst b
    have ha' : a=c^3 := by rw [ha]; ring
    exact ⟨ha',rfl,by rw [he,ha']; ring⟩
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨by ring,by ring,by ring,by rw [h]; ring⟩

/-- A representative satisfying the four quadrics and missing both charts is
the zero vector. Hence a nonzero representative meets at least one chart. -/
theorem quinticQuadrics_cover {a b c d e : K} (h : quinticQuadrics a b c d e)
    (ha : a=0) (hd : d=0) : b=0 ∧ c=0 ∧ e=0 := by
  subst a
  subst d
  obtain ⟨hb,_,hc,he⟩ := h
  simp only [zero_mul,mul_zero,zero_pow (by decide : 2≠0),sub_zero] at hb hc he
  exact ⟨(pow_eq_zero_iff (by decide : 2≠0)).mp hb.symm,
    (pow_eq_zero_iff (by decide : 2≠0)).mp hc.symm,(pow_eq_zero_iff (by decide : 2≠0)).mp he⟩

end OddPerfect
