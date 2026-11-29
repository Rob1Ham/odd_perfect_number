module
public import OddPerfect.FiveThirdsIntervalInput
public import OddPerfect.SpoofBoxes
import Mathlib.Tactic.Ring

/-!
# The smaller bases of an eight-prime residual cofactor

BRANCH_MAP: A1.
Closure: Bound the second, third and fourth of the five free bases so that
their contributions to the return at 21491 are covered by the small-root tests.
-/

public section
namespace OddPerfect.FiveThirds
namespace EightCover

private structure R where
  n : ℕ
  d : ℕ
  pos : 0 < d

private def R.val (x : R) : ℚ := (x.n : ℚ) / x.d
private def times (x y : R) : R := ⟨x.n*y.n,x.d*y.d,Nat.mul_pos x.pos y.pos⟩
private def power (x : R) (k : ℕ) : R := ⟨x.n^k,x.d^k,pow_pos x.pos k⟩
private def norm : R := ⟨2815321,2950753,by decide⟩
private def lim (p : ℕ) : R := ⟨max 2 p,max 2 p-1,by omega⟩
private def geo (p e : ℕ) : R :=
  ⟨(max 2 p)^(e+1)-1,(max 2 p-1)*(max 2 p)^e,Nat.mul_pos (by omega) (pow_pos (by omega) _)⟩
private def L (a : ℕ) := times (times (times norm (geo 131 10)) (geo 21491 28)) (geo a 4)
private def H (a : ℕ) := times (times (times (times norm (lim 131)) (lim 21491))
    (lim 7000000000000)) (lim a)
private def lb (a b : ℕ) := times (L a) (geo b 4)
private def hb (a b : ℕ) := times (H a) (lim b)
private def hz (a b : ℕ) := times (hb a b) (power (lim 12000000) 2)
private def low (a b : ℕ) := let t := lb a b; max b (t.n / (t.d-t.n))
private def high (a b : ℕ) :=
  let t := hz a b
  if t.d ≤ t.n then 19999 else min 19999 (max 2 (t.d / (t.d-t.n)))
private theorem high_ge_two (a b : ℕ) : 2 ≤ high a b := by
  by_cases h : (hz a b).d ≤ (hz a b).n
  · simp [high,h]
  · simp only [high,h,ite_false,le_min_iff]
    exact ⟨by decide,le_max_left ..⟩

private def above (t : R) := decide (t.d ≤ t.n)
private def below (t : R) := decide (t.n ≤ t.d)

private theorem above_sound {t : R} (h : above t) : 1 ≤ t.val := by
  rw [R.val, le_div_iff₀ (by exact_mod_cast t.pos : (0:ℚ)<t.d), one_mul]
  exact_mod_cast (of_decide_eq_true h : t.d ≤ t.n)
private theorem below_sound {t : R} (h : below t) : t.val ≤ 1 := by
  rw [R.val, div_le_iff₀ (by exact_mod_cast t.pos : (0:ℚ)<t.d), one_mul]
  exact_mod_cast (of_decide_eq_true h : t.n ≤ t.d)

@[local simp] private theorem times_val (v w : R) : (times v w).val = v.val*w.val := by
  simp only [R.val,times,Nat.cast_mul,div_mul_div_comm]
@[local simp] private theorem power_val (v : R) (k : ℕ) : (power v k).val = v.val^k := by
  simp only [R.val,power,Nat.cast_pow,div_pow]
private theorem geo_val {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : (geo p e).val = componentAbundancy p e := by
  simpa only [R.val,geo,max_eq_right hp,SpoofBox.Ratio.geometric,SpoofBox.Ratio.value] using
    SpoofBox.geometric_value (b:=p) (by omega) e
private theorem lim_val {p : ℕ} (hp : 2 ≤ p) : (lim p).val = primeAbundancyLimit p := by
  simp only [R.val,lim,max_eq_right hp,primeAbundancyLimit]

private def eligible (p : ℕ) : Bool :=
  p%6==5 && p != 131 && (p == 5 || p%5 != 0) && (p == 7 || p%7 != 0)
private def candidates (i j : ℕ) : List ℕ := (List.range' (i+1) (j-i)).filter eligible
private theorem mem_candidates {p i j : ℕ} (hp : p.Prime) (hr : p%6=5)
    (hn : p≠131) (hi : i<p) (hj : p≤j) : p∈candidates i j := by
  have ok (d : ℕ) (hd : 1 < d) : p=d ∨ p%d≠0 := by
    by_cases h : p%d=0
    · have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    · exact Or.inr h
  simp only [candidates, List.mem_filter, List.mem_range', eligible, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Nat.one_mul]
  exact ⟨⟨p-(i+1), by omega, by omega⟩, ⟨⟨⟨hr,hn⟩,ok 5 (by decide)⟩,ok 7 (by decide)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem prefix_checks : ∀ a ∈ [29,41,47,53],
    below (times (H a) (power (lim 1000) 4)) = true ∧
    ∀ b ∈ candidates a 999, above (lb a b) = true ∨
      (below (times (hb a b) (power (lim 20000) 3)) = true ∧
       (low a b ≤ b ∨ above (times (lb a b) (geo (low a b) 4)) = true) ∧
       (19999 ≤ high a b ∨ below (times (hz a b) (lim (high a b+1))) = true) ∧
       ∀ c ∈ candidates (low a b) (high a b),
         above (times (lb a b) (geo c 4)) = true ∨ below (times (hz a b) (lim c)) = true) := by
  decide +kernel

private theorem val_nonneg (x : R) : 0 ≤ x.val := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Numerical bounds on the ordered bases. The input inequalities express
the necessary partial-product conditions after retaining or discarding
components. The four least-prime choices share the same three cutoffs. -/
private theorem prefix_bounds {a b c d : ℕ} (ha : a∈[29,41,47,53])
    (hab : a<b) (hbc : b<c)
    (bp : b.Prime) (cp : c.Prime) (br : b%6=5) (cr : c%6=5)
    (bn : b≠131) (cn : c≠131)
    (lb1 : (lb a b).val<1) (lb2 : (lb a b).val * componentAbundancy c 4 < 1)
    (hb1 : 1 < (H a).val * primeAbundancyLimit b ^ 4)
    (hb2 : 1 < (hb a b).val * primeAbundancyLimit c ^ 3)
    (hb3 : 1 < (hb a b).val * primeAbundancyLimit c * primeAbundancyLimit d ^ 2) :
    b < 1000 ∧ c < 20000 ∧ d ≤ 12000000 := by
  have ⟨cutB, rest⟩ := prefix_checks a ha
  have limit_nonneg (p : ℕ) : 0 ≤ primeAbundancyLimit p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have B : b<1000 := by
    by_contra! h
    have hc := below_sound cutB
    simp only [times_val,power_val,lim_val (by decide : 2≤1000)] at hc
    exact hb1.not_ge <| le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (limit_nonneg b) (primeAbundancyLimit_antitone (by decide) h) 4)
      (val_nonneg _)) hc
  obtain blo | ⟨cutC,lowC,highC,between⟩ := rest b (mem_candidates bp br bn hab (Nat.le_of_lt_succ B))
  · exact (lb1.not_ge (above_sound blo)).elim
  have C : c<20000 := by
    by_contra! h
    have hc := below_sound cutC
    simp only [times_val,power_val,lim_val (by decide : 2≤20000)] at hc
    exact hb2.not_ge <| le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (limit_nonneg c) (primeAbundancyLimit_antitone (by decide) h) 3)
      (val_nonneg _)) hc
  refine ⟨B,C,?_⟩
  by_contra! D
  have want : 1 < (hz a b).val * primeAbundancyLimit c := by
    simp only [hz,times_val,power_val,lim_val (by decide : 2≤12000000)]
    rw [mul_right_comm]
    exact hb3.trans_le <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (limit_nonneg d) (primeAbundancyLimit_antitone (by decide) D.le) 2)
      (mul_nonneg (val_nonneg _) (limit_nonneg c))
  have lo : low a b < c := by
    rcases lowC with h | h
    · exact h.trans_lt hbc
    by_contra! hle
    have h2 := cp.two_le.trans hle
    have hh := above_sound h
    rw [times_val,geo_val h2] at hh
    exact lb2.not_ge <| hh.trans <| mul_le_mul_of_nonneg_left
      (componentAbundancy_antitone cp.pos hle _) (val_nonneg _)
  have hi : c ≤ high a b := by
    rcases highC with h | h
    · exact (Nat.le_of_lt_succ C).trans h
    by_contra! hgt
    have hpos : 1 < high a b + 1 := Nat.lt_succ_of_le (Nat.le_trans (by decide : 1≤2) (high_ge_two a b))
    have hh := below_sound h
    rw [times_val,lim_val hpos] at hh
    exact want.not_ge <| le_trans (mul_le_mul_of_nonneg_left
      (primeAbundancyLimit_antitone hpos hgt) (val_nonneg _)) hh
  rcases between c (mem_candidates cp cr cn lo hi) with h|h
  · have H := above_sound h
    rw [times_val,geo_val cp.two_le] at H
    exact lb2.not_ge H
  · have H := below_sound h
    rw [times_val,lim_val cp.two_le] at H
    exact want.not_ge H


private theorem extend_product {l h x y : ℚ} (pref : 0≤l ∧ l≤h) (hx : 0≤x) (hxy : x≤y) :
    0≤l*x ∧ l*x≤h*y :=
  ⟨mul_nonneg pref.1 hx, mul_le_mul pref.2 hxy hx (pref.1.trans pref.2)⟩

private theorem five_product {k a b c d x A B C D X : ℚ} (hk : 0≤k)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (hx : 0≤x)
    (aA : a≤A) (bB : b≤B) (cC : c≤C) (dD : d≤D) (xX : x≤X) :
    k*a*b*c*d*x ≤ k*A*B*C*D*X := by
  have p1 := extend_product (⟨hk,le_rfl⟩ : 0≤k ∧ k≤k) ha aA
  have p2 := extend_product p1 hb bB
  have p3 := extend_product p2 hc cC
  have p4 := extend_product p3 hd dD
  exact (extend_product p4 hx xX).2

private theorem smaller_from_products {a b c d x : ℕ} (e : ℕ → ℕ)
    (ha : a∈[29,41,47,53]) (ord : [a,b,c,d,x].Pairwise (· < ·))
    (hadm : ∀ p ∈ [a,b,c,d,x], 29 ≤ p ∧ p.Prime ∧ p%6=5 ∧ p≠131 ∧ 4≤e p)
    (hlo : componentAbundancy 131 10 * componentAbundancy 21491 28 *
      ([a,b,c,d,x].map (fun p => componentAbundancy p (e p))).prod < (2950753/2815321 : ℚ))
    (hhi : (2950753/2815321 : ℚ) < primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit 7000000000000 * ([a,b,c,d,x].map (fun p => componentAbundancy p (e p))).prod) :
    b < 1000 ∧ c < 20000 ∧ d ≤ 12000000 := by
  let f := fun p => componentAbundancy p (e p)
  have A := hadm a (by simp)
  have B := hadm b (by simp)
  have C := hadm c (by simp)
  have D := hadm d (by simp)
  have X := hadm x (by simp)
  have ⟨o_a, ord⟩ := List.pairwise_cons.mp ord
  have ⟨o_b, ord⟩ := List.pairwise_cons.mp ord
  have ⟨o_c, ord⟩ := List.pairwise_cons.mp ord
  have ⟨o_d, _⟩ := List.pairwise_cons.mp ord
  have ab := o_a b (by simp)
  have bc := o_b c (by simp)
  have cd := o_c d (by simp)
  have dx := o_d x (by simp)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hlo hhi
  let G := componentAbundancy
  let V := primeAbundancyLimit
  let N := norm.val
  have Gpos (p e : ℕ) : 0 ≤ G p e := zero_le_one.trans (one_le_componentAbundancy p e)
  have Vpos (p : ℕ) : 0 ≤ V p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have Npos : 0 < N := by change 0 < (2815321/2950753 : ℚ); decide +kernel
  have fpos (p : ℕ) : 0 ≤ f p := Gpos _ _
  have low4 {p : ℕ} (hp : 2≤p) (he : 4≤e p) : G p 4 ≤ f p :=
    (componentAbundancy_strictMono (by omega : 0<p)).monotone he
  have up {p q : ℕ} (hq : 2≤q) (hqp : q≤p) : f p ≤ V q := by
    have hp : 2≤p := hq.trans hqp
    have hUpper : f p ≤ V p := by
      simpa only [f,V,primeAbundancyLimit, Nat.cast_sub (by omega : 1≤p),Nat.cast_one] using
        (componentAbundancy_lt_limit hp (e p)).le
    exact hUpper.trans (primeAbundancyLimit_antitone hq hqp)
  have lowBound : N*G 131 10*G 21491 28*f a*f b*f c*f d*f x < 1 := by
    calc
      _ = N*(G 131 10*G 21491 28*(f a*(f b*(f c*(f d*f x))))) := by ring
      _ < N*(2950753/2815321) := mul_lt_mul_of_pos_left hlo Npos
      _ = 1 := by change (2815321/2950753 : ℚ)*(2950753/2815321)=1; decide +kernel
  have highBound : 1 < N*V 131*V 21491*V 7000000000000*f a*f b*f c*f d*f x := by
    calc
      1 = N*(2950753/2815321) := by change (1:ℚ)=(2815321/2950753)*(2950753/2815321); decide +kernel
      _ < N*(V 131*V 21491*V 7000000000000*(f a*(f b*(f c*(f d*f x))))) :=
        mul_lt_mul_of_pos_left hhi Npos
      _ = _ := by ring
  have LB : (lb a b).val * G c 4 < 1 := by
    rw [lb,times_val,L,times_val,times_val,times_val,geo_val (by omega : 2≤a),
      geo_val (by omega : 2≤b),geo_val (by decide : 2≤131),geo_val (by decide : 2≤21491)]
    change N*G 131 10*G 21491 28*G a 4*G b 4*G c 4 < 1
    calc
      _ = N*G 131 10*G 21491 28*G a 4*G b 4*G c 4*1*1 := by ring
      _ ≤ N*G 131 10*G 21491 28*f a*f b*f c*f d*f x := by
        exact five_product (mul_nonneg (mul_nonneg Npos.le (Gpos _ _)) (Gpos _ _))
          (Gpos _ _) (Gpos _ _) (Gpos _ _) zero_le_one zero_le_one
          (low4 A.2.1.two_le A.2.2.2.2) (low4 B.2.1.two_le B.2.2.2.2)
          (low4 C.2.1.two_le C.2.2.2.2) (one_le_componentAbundancy _ _) (one_le_componentAbundancy _ _)
      _ < 1 := lowBound
  have LB1 : (lb a b).val < 1 := lt_of_le_of_lt
    (le_mul_of_one_le_right (val_nonneg _) (one_le_componentAbundancy c 4)) LB
  have HA : (H a).val = N*V 131*V 21491*V 7000000000000*V a := by
    simp only [H,times_val,lim_val (by omega : 2≤a),lim_val (by decide : 2≤131),
      lim_val (by decide : 2≤21491),lim_val (by decide : 2≤7000000000000)]; rfl
  have HB : (hb a b).val = (H a).val*V b := by simp only [hb,times_val,lim_val (by omega : 2≤b)]; rfl
  have upper {B' C' D' X' : ℚ} (bb : f b≤B') (cc : f c≤C') (dd : f d≤D') (xx : f x≤X') :
      1 < (H a).val*B'*C'*D'*X' := by
    rw [HA]
    exact highBound.trans_le <| five_product
      (mul_nonneg (mul_nonneg (mul_nonneg Npos.le (Vpos _)) (Vpos _)) (Vpos _))
      (fpos a) (fpos b) (fpos c) (fpos d) (fpos x) (up A.2.1.two_le le_rfl) bb cc dd xx
  have upb : 1 < (H a).val*V b^4 := by
    rw [show (H a).val*V b^4 = (H a).val*V b*V b*V b*V b by ring]
    exact upper (up B.2.1.two_le le_rfl) (up B.2.1.two_le bc.le)
      (up B.2.1.two_le (bc.trans cd).le) (up B.2.1.two_le ((bc.trans cd).trans dx).le)
  have upc : 1 < (hb a b).val*V c^3 := by
    rw [HB,show (H a).val*V b*V c^3 = (H a).val*V b*V c*V c*V c by ring]
    exact upper (up B.2.1.two_le le_rfl) (up C.2.1.two_le le_rfl)
      (up C.2.1.two_le cd.le) (up C.2.1.two_le (cd.trans dx).le)
  have upd : 1 < (hb a b).val*V c*V d^2 := by
    rw [HB,show (H a).val*V b*V c*V d^2 = (H a).val*V b*V c*V d*V d by ring]
    exact upper (up B.2.1.two_le le_rfl) (up C.2.1.two_le le_rfl)
      (up D.2.1.two_le le_rfl) (up D.2.1.two_le dx.le)
  exact prefix_bounds ha ab bc B.2.1 C.2.1 B.2.2.1 C.2.2.1 B.2.2.2.1 C.2.2.2.1 LB1 LB upb upc upd


/-- With the four possible minima, reserving a prime above seven trillion
bounds the next three bases before their exponents are known. -/
theorem smaller_bases {u P a b c d x : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hP : P ∈ u.primeFactors) (hbig : 7000000000000 < P)
    (hf : freeBases u P = [a,b,c,d,x]) (ha : a∈[29,41,47,53]) :
    b < 1000 ∧ c < 20000 ∧ d ≤ 12000000 := by
  have ord := freeBases_sorted u P
  rw [hf] at ord
  have hadm := freeBases_admissible (P:=P) hu hsq h hs
  rw [hf] at hadm
  obtain ⟨lo,hi⟩ := freeBases_product_bounds hu hsq h hs hP (by decide) hbig
  rw [hf] at lo hi
  apply smaller_from_products (u.factorization ·) ha ord _ lo hi
  intro p hp
  obtain ⟨h29, prime,mod6, n131, _, h4,_⟩ := hadm p hp
  exact ⟨h29,prime,mod6,n131,h4⟩

end EightCover
end OddPerfect.FiveThirds
