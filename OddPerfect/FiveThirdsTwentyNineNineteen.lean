module

public import OddPerfect.FiveThirdsEightMinima
public import OddPerfect.FiveThirdsEightLengths
import OddPerfect.IndexSieveCore
import Mathlib.Tactic.Primality

/-!
# The exponent of 29 when eight residual primes remain

BRANCH_MAP: A1.
Closure: Exclude every eight-prime residual support for which 29 occurs and
19 divides its exponent plus one. Two tabulated prime divisors of the
length-19 sum fix the fourth and fifth free primes. The exact abundancy
then traps the third free prime between consecutive integers.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private abbrev smallTarget : ℕ := 1386659
private abbrev largeTarget : ℕ := 157193380600163813309
private abbrev target : ℚ := 2950753 / 2815321
private abbrev L := primeAbundancyLimit
private abbrev H := componentAbundancy

private theorem largeTarget_prime : Nat.Prime largeTarget := by
  primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2,13,19,79,47279,42597286601]},
    .lucas {root := 3, primeFactors := [2,5,11,353,54851]}])
    [(by norm_num : Nat.Prime 47279), (by norm_num : Nat.Prime 54851)]

private def lowerCoeff : ℚ := H 131 10 * H 21491 28 * H 29 6 * H smallTarget 1 * H largeTarget 1
private def upperCoeff : ℚ := L 131 * L 21491 * L (10^31) * L 29 * L smallTarget * L largeTarget

/-- The certificate below checks both sides at this integer; its construction
does not require any rounding assumption in the proof. -/
private def cutoff (b : ℕ) : ℕ :=
  let r := target / (upperCoeff * L b)
  let z := r / (r - 1)
  z.num.toNat / z.den

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cuts : ∀ i : Fin 75, let b := 251+6*i.val; let n := cutoff b
    1 ≤ n ∧ upperCoeff * L b * L (n+1) ≤ target ∧
    (n ≤ b ∨ target ≤ lowerCoeff * H b 4 * H n 4) := by
  decide +kernel

private theorem H_nonneg (p e : ℕ) : 0 ≤ H p e := zero_le_one.trans (one_le_componentAbundancy _ _)
private theorem L_nonneg (p : ℕ) : 0 ≤ L p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem no_third {b c : ℕ} (lo : 251 ≤ b) (hi : b ≤ 700) (modB : b%6=5)
    (bc : b<c) (lower : lowerCoeff * H b 4 * H c 4 < target)
    (upper : target < upperCoeff * L b * L c) : False := by
  let i : Fin 75 := ⟨(b-251)/6, by omega⟩
  have hb : 251 + 6*i.val = b := by dsimp [i]; omega
  have rows := cuts i
  dsimp only at rows
  rw [hb] at rows
  obtain ⟨hpos, upperCut, lowerCut⟩ := rows
  have cc : c ≤ cutoff b := by
    by_contra! hc
    have mono := primeAbundancyLimit_antitone (p:=cutoff b+1) (by omega) hc
    apply upper.not_ge
    exact (mul_le_mul_of_nonneg_left mono (mul_nonneg (by decide +kernel : 0 ≤ upperCoeff) (L_nonneg _))).trans upperCut
  rcases lowerCut with impossible | lowerCut
  · omega
  · have mono := componentAbundancy_antitone (b:=c) (by omega) cc 4
    exact lower.not_ge (lowerCut.trans (mul_le_mul_of_nonneg_left mono
      (mul_nonneg (by decide +kernel : 0 ≤ lowerCoeff) (H_nonneg _ _))))

private theorem forced_free {u P q : ℕ} (hu : u≠0) (h : ResidualBalance u)
    (h29 : 29 ∈ u.primeFactors) (hl : 19 ∣ u.factorization 29 + 1)
    (hq : q.Prime) (hqbig : 21491<q) (hqP : q<P) (hw : q ∣ ∑ i ∈ range 19, 29^i) :
    q ∈ freeBases u P := by
  have hs : q ∣ sigma 1 (29^(19-1)) := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 29)]
    exact hw
  have comp := hs.trans (sigma_dvd_of_length_dvd (by decide : Nat.Prime 29) (by decide) hl)
  have out : q ∣ sigma 1 u := by
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hu]
    exact comp.trans (dvd_prod_of_mem _ h29)
  have away : ¬q ∣ 13*61^3 := by
    intro hqnum
    rcases hq.dvd_mul.mp hqnum with h13 | h61
    · have := Nat.le_of_dvd (by decide : 0<13) h13
      omega
    · have := Nat.le_of_dvd (by decide : 0<61) (hq.dvd_of_dvd_pow h61)
      omega
  have dvdU := (hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right out (131*21491))).resolve_left away
  exact mem_freeBases.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,dvdU,hu⟩,by omega,by omega,by omega⟩

private theorem ordered_mul {a A b B : ℚ} (x : 0≤a ∧ a≤A) (y : 0≤b ∧ b≤B) :
    0≤a*b ∧ a*b≤A*B :=
  ⟨mul_nonneg x.1 y.1, mul_le_mul x.2 y.2 y.1 (x.1.trans x.2)⟩

private theorem ordered_slots {i j s x : ℕ} (ij : i<j) (sx : s<x)
    (first : i=s ∨ i=x) (second : j=s ∨ j=x) : s=i ∧ x=j := by omega

/-- This excludes every multiple of 19 at the exponent length, irrespective
of which second prime follows 29. -/
theorem eight_nineteen_not_dvd_twenty_nine_length {u : ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) (hk : u.primeFactors.card=8)
    (h29 : 29∈u.primeFactors) : ¬19 ∣ u.factorization 29+1 := by
  intro length
  obtain ⟨a,b,c,s,x,P,hP,big,ordered,ab,bc,cs,sx,xP,csmall,_,options⟩ :=
    eight_remaining_prefixes hu hsq h hs hk
  have h29free : 29 ∈ freeBases u P := mem_freeBases.mpr ⟨h29,by decide,by decide,by omega⟩
  have ha : a=29 := by
    have mem := ordered ▸ h29free
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have amin := residual_prime_ge_twenty_nine hu h (mem_freeBases.mp
      (show a∈freeBases u P by simp [ordered])).1
    omega
  subst a
  obtain ⟨blo,bhi⟩ : 251≤b ∧ b≤700 := by rcases options with H|H|H <;> omega
  have place {q : ℕ} (hq : q.Prime) (low : 21491<q) (up : q<10^31)
      (div : q ∣ ∑ i ∈ range 19, 29^i) : q=s ∨ q=x := by
    have yes := forced_free hu h h29 length hq low (up.trans big) div
    rw [ordered] at yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at yes
    omega
  have first := place (q:=smallTarget) (by norm_num) (by decide) (by decide) (by decide)
  have second := place largeTarget_prime (by decide) (by decide) (by decide)
  obtain ⟨hsval,hxval⟩ := ordered_slots (by decide : smallTarget<largeTarget) sx first second
  subst s; subst x
  let f := fun p => H p (u.factorization p)
  have adm := freeBases_admissible (P:=P) hu hsq h hs
  have lower {p e : ℕ} (pos : 0<p) (he : e≤u.factorization p) : H p e ≤ f p :=
    (componentAbundancy_strictMono pos).monotone he
  have upper {p : ℕ} (pos : 1<p) : f p ≤ L p := by
    simpa [f,primeAbundancyLimit,Nat.cast_sub pos.le] using (componentAbundancy_lt_limit pos (u.factorization p)).le
  have get {p : ℕ} (hp : p∈[29,b,c,smallTarget,largeTarget]) := adm p (ordered ▸ hp)
  have B := get (by simp : b∈[29,b,c,smallTarget,largeTarget])
  have C := get (by simp : c∈[29,b,c,smallTarget,largeTarget])
  have S := get (by simp : smallTarget∈[29,b,c,smallTarget,largeTarget])
  have X := get (by simp : largeTarget∈[29,b,c,smallTarget,largeTarget])
  have hL := Nat.le_of_dvd (Nat.succ_pos _) length
  have l29 := lower (p:=29) (e:=6) (by decide) (by omega)
  have lb := lower B.2.1.pos B.2.2.2.2.2.1
  have lc := lower C.2.1.pos C.2.2.2.2.2.1
  have ls := lower (p:=smallTarget) (e:=1) (by decide) ((by decide : 1≤4).trans S.2.2.2.2.2.1)
  have lx := lower (p:=largeTarget) (e:=1) (by decide) ((by decide : 1≤4).trans X.2.2.2.2.2.1)
  have u29 := upper (p:=29) (by decide)
  have ub := upper B.2.1.one_lt
  have uc := upper C.2.1.one_lt
  have us := upper (p:=smallTarget) (by decide)
  have ux := upper (p:=largeTarget) (by decide)
  have fn (p : ℕ) : 0 ≤ f p := H_nonneg _ _
  obtain ⟨low,high⟩ := freeBases_product_bounds hu hsq h hs hP (by decide) big
  change _ * ((freeBases u P).map f).prod < _ at low
  change _ < _ * ((freeBases u P).map f).prod at high
  rw [ordered] at low high
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at low high
  apply no_third blo bhi B.2.2.1 bc
  · calc
      lowerCoeff * H b 4 * H c 4 =
          H 131 10 * H 21491 28 * (H 29 6 * (H b 4 * (H c 4 * (H smallTarget 1 * H largeTarget 1)))) := by unfold lowerCoeff; ac_rfl
      _ ≤ H 131 10 * H 21491 28 * (f 29 * (f b * (f c * (f smallTarget * f largeTarget)))) := by
        have bound := ordered_mul ⟨H_nonneg _ _,l29⟩ (ordered_mul ⟨H_nonneg _ _,lb⟩
          (ordered_mul ⟨H_nonneg _ _,lc⟩ (ordered_mul ⟨H_nonneg _ _,ls⟩ ⟨H_nonneg _ _,lx⟩)))
        exact mul_le_mul_of_nonneg_left bound.2 (mul_nonneg (H_nonneg _ _) (H_nonneg _ _))
      _ < _ := low
  · calc
      _ < _ := high
      _ ≤ L 131 * L 21491 * L (10^31) * (L 29 * (L b * (L c * (L smallTarget * L largeTarget)))) := by
        have bound := ordered_mul ⟨fn _,u29⟩ (ordered_mul ⟨fn _,ub⟩ (ordered_mul ⟨fn _,uc⟩
          (ordered_mul ⟨fn _,us⟩ ⟨fn _,ux⟩)))
        exact mul_le_mul_of_nonneg_left bound.2 (mul_nonneg (mul_nonneg (L_nonneg _) (L_nonneg _)) (L_nonneg _))
      _ = upperCoeff * L b * L c := by unfold upperCoeff; ac_rfl

end OddPerfect.FiveThirds
