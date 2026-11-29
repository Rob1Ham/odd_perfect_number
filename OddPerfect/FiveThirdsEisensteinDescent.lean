module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Descent at 61 in the Eisenstein integers

BRANCH_MAP: A1.
Closure: Remove the external Mordell premise in the full arbitrary-61-exponent
restriction by reducing a putative solution to an impossible cubic residue.

The two explicit elements of norm 61 multiply to the integer 61. A primitive
input cannot use both factors. Repeated division therefore extracts a cube
whenever three divides the exponent, without requiring a factorization theorem
for the entire ring of Eisenstein integers.
-/

public section
namespace OddPerfect.FiveThirds

private abbrev E := QuadraticAlgebra ℤ (-1) (-1)
private def leftFactor : E := ⟨9, 4⟩
private def rightFactor : E := ⟨5, -4⟩

private theorem norm_formula (z : E) : z.norm = z.re^2 - z.re*z.im + z.im^2 := by
  rw [QuadraticAlgebra.norm_def]; ring

private theorem split_mod_sixty_one : ∀ a b : ZMod 61, a^2-a*b+b^2=0 →
    (5*a+4*b=0 ∧ -4*a+9*b=0) ∨ (9*a-4*b=0 ∧ 4*a+5*b=0) := by decide +kernel

private theorem one_factor {z : E} (hn : (61 : ℤ) ∣ z.norm) :
    leftFactor ∣ z ∨ rightFactor ∣ z := by
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z.norm 61).mpr hn
  rw [norm_formula] at h0
  push_cast at h0
  have lift {s : ℤ} (h : (s : ZMod 61) = 0) : (61 : ℤ) ∣ s :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd s 61).mp h
  rcases split_mod_sixty_one z.re z.im h0 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · obtain ⟨c,hc⟩ := lift (s := 5*z.re+4*z.im) (by push_cast; exact h1)
    obtain ⟨d,hd⟩ := lift (s := -4*z.re+9*z.im) (by push_cast; exact h2)
    left
    refine ⟨⟨c,d⟩, ?_⟩
    ext
    · change z.re = 9*c + -1*4*d; linarith only [hc,hd]
    · change z.im = 9*d+4*c + -1*4*d; linarith only [hc,hd]
  · obtain ⟨c,hc⟩ := lift (s := 9*z.re-4*z.im) (by push_cast; exact h1)
    obtain ⟨d,hd⟩ := lift (s := 4*z.re+5*z.im) (by push_cast; exact h2)
    right
    refine ⟨⟨c,d⟩, ?_⟩
    ext
    · change z.re = 5*c + -1*(-4)*d; linarith only [hc,hd]
    · change z.im = 5*d+(-4)*c + -1*(-4)*d; linarith only [hc,hd]

private theorem gather (l r u β : E) {n : ℕ} (hn : ¬l*r ∣ l*u)
    (h : u = β*l^n ∨ u = β*r^n) : l*u = β*l^(n+1) := by
  rcases h with h | h
  · rw [h, pow_succ]; ring
  · cases n with
    | zero => simp [h, mul_comm]
    | succ n =>
      exfalso
      apply hn
      exact ⟨β*r^n, by rw [h, pow_succ]; ring⟩

private theorem peel (n : ℕ) {z : E} (hn : z.norm = 13*(61:ℤ)^n)
    (hc : ¬leftFactor*rightFactor ∣ z) :
    ∃ β : E, β.norm = 13 ∧ (z = β*leftFactor^n ∨ z = β*rightFactor^n) := by
  induction n generalizing z with
  | zero => exact ⟨z, by simpa using hn, .inl (by simp)⟩
  | succ n ih =>
    have h61 : (61:ℤ) ∣ z.norm := ⟨13*61^n, by rw [hn, pow_succ]; ring⟩
    have hL : leftFactor.norm = 61 := by decide
    have hR : rightFactor.norm = 61 := by decide
    rcases one_factor h61 with ⟨w,rfl⟩ | ⟨w,rfl⟩
    · rw [map_mul, hL, pow_succ] at hn
      obtain ⟨β,hβ,hw⟩ := ih (z := w) (by linarith only [hn])
        (fun h => hc (h.trans (dvd_mul_left _ _)))
      exact ⟨β,hβ,.inl (gather _ _ _ _ hc hw)⟩
    · rw [map_mul, hR, pow_succ] at hn
      obtain ⟨β,hβ,hw⟩ := ih (z := w) (by linarith only [hn])
        (fun h => hc (h.trans (dvd_mul_left _ _)))
      exact ⟨β,hβ,.inr (gather _ _ _ _ (by rwa [mul_comm rightFactor leftFactor]) hw.symm)⟩

/-- Coordinates of the cube left after separating the norm-13 factor from
an Eisenstein integer of norm 13·61^(3k) and imaginary coefficient −1. -/
theorem eisenstein_cube_coordinates {x k : ℕ} (hk : 0 < k)
    (h : x^2+x+1 = 13 * 61^(3*k)) :
    ∃ a b u v : ℤ, u^2-u*v+v^2 = 13 ∧ (61:ℤ) ∣ a^2-a*b+b^2 ∧
      v*(a^3-3*a*b^2+b^3)+(u-v)*(3*a*b*(a-b)) = -1 := by
  let z : E := ⟨(x:ℤ),-1⟩
  have hn : z.norm = 13*(61:ℤ)^(3*k) := by
    rw [norm_formula]
    change (x:ℤ)^2-x*(-1)+(-1)^2 = _
    push_cast
    have hx : (x:ℤ)^2+x+1 = 13*(61:ℤ)^(3*k) := by exact_mod_cast h
    linarith only [hx]
  have hc : ¬leftFactor*rightFactor ∣ z := by
    rintro ⟨w,hw⟩
    have hi := congrArg QuadraticAlgebra.im hw
    change (-1:ℤ) = 61*w.im + 0*w.re + -1*0*w.im at hi
    omega
  obtain ⟨β,hβ,hs⟩ := peel (3*k) hn hc
  have hfac : ∃ t : E, t.norm=61 ∧ z=β*t^(3*k) := by
    rcases hs with hl | hr
    · exact ⟨leftFactor,by decide,hl⟩
    · exact ⟨rightFactor,by decide,hr⟩
  obtain ⟨t,ht,hz⟩ := hfac
  let g := t^k
  have hcube : z = β*g^3 := by simpa [g, ← pow_mul, Nat.mul_comm k 3] using hz
  have hgd : (61:ℤ) ∣ g.norm := by
    change (61:ℤ) ∣ (t^k).norm
    rw [map_pow,ht]
    exact dvd_pow_self _ hk.ne'
  refine ⟨g.re,g.im,β.re,β.im,(norm_formula β) ▸ hβ,(norm_formula g) ▸ hgd,?_⟩
  have hi := congrArg QuadraticAlgebra.im hcube
  change (-1:ℤ) = (β*g^3).im at hi
  rw [pow_succ, pow_two] at hi
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul] at hi
  linarith only [hi]

end OddPerfect.FiveThirds
