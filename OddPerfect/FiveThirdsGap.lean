module

public import OddPerfect.PomeranceAbundancy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# An integer gap for a pair of limiting abundancies

BRANCH_MAP: ROOT (five-thirds).
Closure: A row with a sufficiently small rational error cannot realize the
index sandwich. The cleared difference is odd and divisible by three.
-/

public section

namespace OddPerfect.FiveThirds

/-- Outward error using the box for the two unknown bases and the exponent floor at x. -/
@[expose] def prefixGapError (g J : ℚ) (xmin xmax ymax e : ℕ) : ℚ :=
  (xmax : ℚ)*ymax*((1-g)+(J-1)) + (ymax : ℚ)/(xmin : ℚ)^e + 1/(xmin : ℚ)^3

/-- Exact finite correction to the limiting abundancy at a base larger than one. -/
theorem prefix_component_correction {p : ℕ} (hp : 1 < p) (e : ℕ) :
    componentAbundancy p e = primeAbundancyLimit p * (1-1/(p : ℚ)^(e+1)) := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hlimit : primeAbundancyLimit p * (1-(p : ℚ)⁻¹) = 1 := by
    rw [primeAbundancyLimit, Nat.cast_sub hp.le, Nat.cast_one]
    field_simp
  rw [one_div, ← inv_pow, ← componentAbundancy_mul_limit_inverse]
  calc
    _ = componentAbundancy p e * (primeAbundancyLimit p * (1-(p : ℚ)⁻¹)) := by rw [hlimit,mul_one]
    _ = _ := by ring

private theorem discrete_gap {a b x y : ℕ} (ha : a%2=0) (hb : b%2=1)
    (hab : a%3=b%3) (hx : x%6=5) (hy : y%6=5) :
    a*(x-1)*(y-1)+3 ≤ b*x*y ∨ b*x*y+3 ≤ a*(x-1)*(y-1) := by
  have h1 : (b*x*y)%2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod b x, hb, show x%2=1 by omega, show y%2=1 by omega]
  have h2 : (a*(x-1)*(y-1))%2 = 0 := by rw [Nat.mul_mod, Nat.mul_mod a, ha]; simp
  have h3 : (b*x*y)%3 = b%3 := by
    rw [Nat.mul_mod, Nat.mul_mod b x, show x%3=2 by omega, show y%3=2 by omega]
    omega
  have h4 : (a*(x-1)*(y-1))%3 = b%3 := by
    rw [Nat.mul_mod, Nat.mul_mod a, show (x-1)%3=1 by omega, show (y-1)%3=1 by omega]
    simpa using hab
  omega

private theorem correction_shortfall {g t v : ℚ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (ht : 0 ≤ t) (hv : 0 ≤ v) : 1 - g*(1-t)*(1-v) ≤ (1-g)+t+v := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hg1) ht, mul_nonneg (sub_nonneg.mpr hg1) hv,
    mul_nonneg (mul_nonneg hg ht) hv]

private theorem box_error {x y xmin xmax ymax e : ℕ} {g J : ℚ}
    (hmin : 1 < xmin) (hl : xmin ≤ x) (hx : x ≤ xmax) (hxy : x ≤ y) (hy : y ≤ ymax)
    (hg1 : g ≤ 1) (hJ : 1 ≤ J) :
    (x : ℚ)*y*(((1-g)+(J-1)) + 1/(x : ℚ)^(e+1) + 1/(y : ℚ)^5) ≤
      prefixGapError g J xmin xmax ymax e := by
  have hxmin : (0 : ℚ) < xmin := by exact_mod_cast (by omega : 0 < xmin)
  have hx0 : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
  have hy0 : (0 : ℚ) < y := by exact_mod_cast (by omega : 0 < y)
  have hl' : (xmin : ℚ) ≤ x := by exact_mod_cast hl
  have hx' : (x : ℚ) ≤ xmax := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  have hy' : (y : ℚ) ≤ ymax := by exact_mod_cast hy
  have hc : 0 ≤ (1-g)+(J-1) := by linarith
  have hcancel : (x : ℚ)*y*(((1-g)+(J-1)) + 1/(x : ℚ)^(e+1) + 1/(y : ℚ)^5) =
      (x : ℚ)*y*((1-g)+(J-1)) + (y : ℚ)/(x : ℚ)^e + (x : ℚ)/(y : ℚ)^4 := by
    rw [pow_succ]
    field_simp
  rw [hcancel]
  unfold prefixGapError
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hx' hy' hy0.le (by positivity)) hc
  · exact div_le_div₀ (hy0.le.trans hy') hy' (pow_pos hxmin _) (pow_le_pow_left₀ hxmin.le hl' e)
  · calc
      (x : ℚ)/(y : ℚ)^4 ≤ (y : ℚ)/(y : ℚ)^4 := by gcongr
      _ = 1/(y : ℚ)^3 := by field_simp
      _ ≤ 1/(xmin : ℚ)^3 :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hxmin _) (pow_le_pow_left₀ hxmin.le (hl'.trans hxy') 3)

/-- With the indicated parity and modulo-three residues, a row whose certified
error is strictly below three cannot satisfy both abundancy bounds. -/
theorem prefix_gap_exclusion {a b x y xmin xmax ymax e : ℕ} {g J : ℚ}
    (ha : a%2=0) (hb : b%2=1) (hab : a%3=b%3) (hx6 : x%6=5) (hy6 : y%6=5)
    (hmin : 1 < xmin) (hl : xmin ≤ x) (hx : x ≤ xmax) (hxy : x ≤ y) (hy : y ≤ ymax)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hJ : 1 ≤ J)
    (hlow : g*primeAbundancyLimit x*primeAbundancyLimit y*
        (1-1/(x : ℚ)^(e+1))*(1-1/(y : ℚ)^5) ≤ (a : ℚ)/b)
    (hhigh : (a : ℚ)/b ≤ primeAbundancyLimit x*primeAbundancyLimit y*J)
    (hgap : (b : ℚ)*primeAbundancyLimit xmin^2*prefixGapError g J xmin xmax ymax e < 3) : False := by
  let U : ℚ := (b : ℚ)*x*y
  let V : ℚ := (a : ℚ)*((x-1 : ℕ) : ℚ)*((y-1 : ℕ) : ℚ)
  let S : ℚ := (b : ℚ)*((x-1 : ℕ) : ℚ)*((y-1 : ℕ) : ℚ)
  let t : ℚ := 1/(x : ℚ)^(e+1)
  let v : ℚ := 1/(y : ℚ)^5
  let E := prefixGapError g J xmin xmax ymax e
  have hb0 : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  have hx1 : (0 : ℚ) < ((x-1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < x-1)
  have hy1 : (0 : ℚ) < ((y-1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < y-1)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have ht : 0 ≤ t := div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  have hv : 0 ≤ v := div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  have hSU : S*(primeAbundancyLimit x*primeAbundancyLimit y) = U := by
    dsimp [S,U,primeAbundancyLimit]
    field_simp
  have hSV : S*((a : ℚ)/b) = V := by
    dsimp [S,V]
    field_simp
  have hLo : U*(g*(1-t)*(1-v)) ≤ V := by
    calc
      _ = S*(g*primeAbundancyLimit x*primeAbundancyLimit y*(1-t)*(1-v)) := by rw [← hSU]; ring
      _ ≤ S*((a : ℚ)/b) := mul_le_mul_of_nonneg_left hlow hS
      _ = V := hSV
  have hHi : V ≤ U*J := by
    calc
      V = S*((a : ℚ)/b) := hSV.symm
      _ ≤ S*(primeAbundancyLimit x*primeAbundancyLimit y*J) := mul_le_mul_of_nonneg_left hhigh hS
      _ = U*J := by rw [← hSU]; ring
  have htogether := mul_le_mul_of_nonneg_left (correction_shortfall hg hg1 ht hv) hU
  have hside1 : U - V ≤ U*(((1-g)+(J-1))+t+v) := by
    have hj := mul_nonneg hU (sub_nonneg.mpr hJ)
    linarith only [hLo,htogether,hj]
  have hside2 : V - U ≤ U*(((1-g)+(J-1))+t+v) := by
    have hrest := mul_nonneg hU (add_nonneg (add_nonneg (sub_nonneg.mpr hg1) ht) hv)
    linarith only [hHi,hrest]
  have hbox : U*(((1-g)+(J-1))+t+v) ≤ (b : ℚ)*E := by
    simpa only [U,E,t,v,mul_assoc] using
      (mul_le_mul_of_nonneg_left (box_error (e:=e) hmin hl hx hxy hy hg1 hJ) hb0.le)
  have hE : 0 ≤ E := by
    have hterm : 0 ≤ (1-g)+(J-1) := add_nonneg (sub_nonneg.mpr hg1) (sub_nonneg.mpr hJ)
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hterm)
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)))
      (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _))
  have hmin1 : 0 < ((xmin-1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < xmin-1)
  have hH : 1 ≤ primeAbundancyLimit xmin := by
    rw [primeAbundancyLimit, le_div_iff₀ hmin1, one_mul]
    exact_mod_cast (by omega : xmin-1 ≤ xmin)
  have hhsq : 1 ≤ primeAbundancyLimit xmin^2 := by
    simpa using pow_le_pow_left₀ zero_le_one hH 2
  have hbare : (b : ℚ)*E < 3 := by
    apply lt_of_le_of_lt _ hgap
    apply mul_le_mul_of_nonneg_right _ hE
    simpa using mul_le_mul_of_nonneg_left hhsq hb0.le
  rcases discrete_gap ha hb hab hx6 hy6 with hd | hd
  · have hsep : V+3 ≤ U := by dsimp only [V,U]; exact_mod_cast hd
    linarith only [hsep,hside1,hbox,hbare]
  · have hsep : U+3 ≤ V := by dsimp only [V,U]; exact_mod_cast hd
    linarith only [hsep,hside2,hbox,hbare]

end OddPerfect.FiveThirds
