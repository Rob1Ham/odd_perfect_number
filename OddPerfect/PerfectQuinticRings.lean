module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-!
# Restrictions of both quintic chart rings to the Laurent overlap

BRANCH_MAP: ROOT. Discharge the chart localization and restriction inputs
for the fixed curve V²=4U⁵−3.
-/

public section
namespace OddPerfect.QuinticRings
open LaurentPolynomial Polynomial
noncomputable section
variable (K : Type*) [Field K]

abbrev A := QuadraticAlgebra (Polynomial K) (4*X^5-3) 0
abbrev B := QuadraticAlgebra (Polynomial K) (4*X-3*X^6) 0
abbrev W := QuadraticAlgebra (LaurentPolynomial K) (4*T 5-3) 0

private def scaledRestriction (r : Polynomial K) (f : Polynomial K →ₐ[K] LaurentPolynomial K)
    (s : LaurentPolynomial K) (h : f r = (4*T 5-3)*s^2) :
    QuadraticAlgebra (Polynomial K) r 0 →ₐ[K] W K where
  toFun x := ⟨f x.re,s*f x.im⟩
  map_zero' := QuadraticAlgebra.ext (map_zero f) (by simp)
  map_one' := QuadraticAlgebra.ext (map_one f) (by change s*f 0=0; simp)
  map_add' x y := QuadraticAlgebra.ext (map_add f _ _) (by simp [mul_add])
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · change f (x.re*y.re+r*x.im*y.im)=f x.re*f y.re+(4*T 5-3)*(s*f x.im)*(s*f y.im)
      simp only [map_add,map_mul,h]
      ring
    · simp [QuadraticAlgebra.im_mul]
      ring
  commutes' r := QuadraticAlgebra.ext (f.commutes r) (by change s*f 0=0; simp)

private theorem affine_relation : Polynomial.aeval (T 1 : LaurentPolynomial K) (4*X^5-3 : Polynomial K) =
    (4*T 5-3)*1^2 := by simp [T_pow,map_ofNat]

private theorem infinity_relation : Polynomial.aeval (T (-1) : LaurentPolynomial K) (4*X-3*X^6 : Polynomial K) =
    (4*T 5-3)*(T (-3))^2 := by
  simp only [map_sub,map_mul,map_pow,map_ofNat,Polynomial.aeval_X,T_pow]
  norm_num
  rw [sub_mul,mul_assoc,← T_add]
  norm_num

/-- The first restriction sends the polynomial coordinate to T and preserves
the quadratic generator. -/
def restrictA : A K →ₐ[K] W K := scaledRestriction K _ (Polynomial.aeval (T 1)) 1 (affine_relation K)

/-- The second restriction sends the polynomial coordinate to T⁻¹ and the
quadratic generator to T⁻³ times the quadratic generator on the overlap. -/
def restrictB : B K →ₐ[K] W K := scaledRestriction K _ (Polynomial.aeval (T (-1))) (T (-3))
  (infinity_relation K)

@[simp] theorem restrictA_re (x : A K) :
    (restrictA K x).re=Polynomial.aeval (T 1) x.re := by rfl

@[simp] theorem restrictA_im (x : A K) :
    (restrictA K x).im=Polynomial.aeval (T 1) x.im := one_mul _

@[simp] theorem restrictB_re (x : B K) :
    (restrictB K x).re=Polynomial.aeval (T (-1)) x.re := by rfl

@[simp] theorem restrictB_im (x : B K) :
    (restrictB K x).im=T (-3)*Polynomial.aeval (T (-1)) x.im := by rfl


private theorem clearTwo (u v : LaurentPolynomial K) :
    ∃ n : ℕ, ∃ p q : Polynomial K, toLaurent p=u*T n ∧ toLaurent q=v*T n := by
  obtain ⟨j,p,hp⟩ := exists_T_pow u
  obtain ⟨k,q,hq⟩ := exists_T_pow v
  refine ⟨j+k,p*X^k,q*X^j,?_,?_⟩ <;>
    simp only [map_mul,toLaurent_X_pow,Nat.cast_add,T_add,hp,hq] <;> ring

/-- The square root generator may be scaled by a Laurent unit while clearing
two Laurent coefficients with a common power of the chart parameter. -/
private theorem restrictionLocalization (r : Polynomial K)
    (f : QuadraticAlgebra (Polynomial K) r 0 →ₐ[K] W K)
    (j : LaurentPolynomial K ≃ₐ[K] LaurentPolynomial K) (s t : LaurentPolynomial K)
    (hst : s*t=1)
    (fr : ∀ x, (f x).re=j (toLaurent x.re))
    (fi : ∀ x, (f x).im=s*j (toLaurent x.im)) :
    letI := f.toRingHom.toAlgebra
    IsLocalization.Away (QuadraticAlgebra.C X : QuadraticAlgebra (Polynomial K) r 0) (W K) := by
  let R := QuadraticAlgebra (Polynomial K) r 0
  let : Algebra R (W K) := f.toRingHom.toAlgebra
  let x : R := QuadraticAlgebra.C X
  have par : algebraMap R (W K) x=algebraMap (LaurentPolynomial K) (W K) (j (T 1)) := by
    apply QuadraticAlgebra.ext
    · change (f x).re=j (T 1)
      rw [fr]
      exact congrArg j toLaurent_X
    · change (f x).im=0
      simp [fi,x]
  have powMap (n : ℕ) : algebraMap R (W K) x ^ n =
      QuadraticAlgebra.C (j (T n)) := by
    rw [par,← map_pow,← map_pow,T_pow,mul_one]
    rfl
  have injective : Function.Injective f := by
    intro a b h
    have hre := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    rw [fr,fr] at hre
    rw [fi,fi] at him
    have cancel : t*(s*j (toLaurent a.im))=t*(s*j (toLaurent b.im)) := congrArg (t*·) him
    rw [← mul_assoc,← mul_assoc,mul_comm t s,hst,one_mul,one_mul] at cancel
    exact QuadraticAlgebra.ext (toLaurent_injective (j.injective hre))
      (toLaurent_injective (j.injective cancel))
  apply IsLocalization.Away.mk x
  · rw [par]
    exact ((isUnit_T (1:ℤ)).map j.toRingHom).map (algebraMap _ (W K))
  · intro w
    obtain ⟨n,p,q,hp,hq⟩ := clearTwo K (j.symm w.re) (j.symm (t*w.im))
    have pre := congrArg j hp
    have pim := congrArg j hq
    simp only [map_mul,AlgEquiv.apply_symm_apply] at pre pim
    refine ⟨n,⟨p,q⟩,?_⟩
    rw [powMap]
    apply QuadraticAlgebra.ext
    · change w.re*j (T n)+(4*T 5-3)*w.im*0 = (f ⟨p,q⟩).re
      simpa only [mul_zero,add_zero,fr] using pre.symm
    · change w.re*0+w.im*j (T n)+0*w.im*0 = (f ⟨p,q⟩).im
      rw [fi]
      change _=s*j (toLaurent q)
      rw [pim]
      simp only [mul_zero,zero_add,zero_mul,add_zero,← mul_assoc,hst,one_mul]
  · intro a b h
    exact ⟨0,by rw [injective h]⟩

private theorem aeval_one_eq : (Polynomial.aeval (T 1) : Polynomial K →ₐ[K] LaurentPolynomial K) =
    toLaurentAlg := Polynomial.algHom_ext (by simp [toLaurent_X])

private theorem aeval_neg_eq : (Polynomial.aeval (T (-1)) : Polynomial K →ₐ[K] LaurentPolynomial K) =
    (invert (R:=K)).toAlgHom.comp toLaurentAlg :=
  Polynomial.algHom_ext (by simp [toLaurent_X])

/-- Algebra over the affine chart supplied by its restriction to the overlap. -/
instance affineOverlapAlgebra : Algebra (A K) (W K) := (restrictA K).toRingHom.toAlgebra

/-- Algebra over the infinity chart supplied by its restriction to the overlap. -/
instance infinityOverlapAlgebra : Algebra (B K) (W K) := (restrictB K).toRingHom.toAlgebra

@[simp] theorem affine_algebraMap (x : A K) : algebraMap (A K) (W K) x = restrictA K x := by rfl

@[simp] theorem infinity_algebraMap (x : B K) : algebraMap (B K) (W K) x = restrictB K x := by rfl

instance affineOverlapTower : IsScalarTower K (A K) (W K) :=
  IsScalarTower.of_algebraMap_eq (fun r => ((restrictA K).commutes r).symm)

instance infinityOverlapTower : IsScalarTower K (B K) (W K) :=
  IsScalarTower.of_algebraMap_eq (fun r => ((restrictB K).commutes r).symm)

/-- The overlap is exactly the localization of the first chart at u. -/
instance affineOverlapLocalization :
    IsLocalization.Away (QuadraticAlgebra.C X : A K) (W K) :=
  restrictionLocalization K _ (restrictA K) (AlgEquiv.refl : LaurentPolynomial K ≃ₐ[K] _)
    1 1 (by simp) (fun x => by simp [aeval_one_eq]) (fun x => by simp [aeval_one_eq])

/-- The same overlap is exactly the localization of the second chart at t. -/
instance infinityOverlapLocalization :
    IsLocalization.Away (QuadraticAlgebra.C X : B K) (W K) :=
  restrictionLocalization K _ (restrictB K) (invert (R:=K)) (T (-3)) (T 3)
    (by rw [← T_add]; norm_num) (fun x => by simp [aeval_neg_eq]) (fun x => by simp [aeval_neg_eq])


end
end OddPerfect.QuinticRings
