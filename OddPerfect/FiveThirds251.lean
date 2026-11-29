module

public import OddPerfect.FiveThirds251Exponent
public import OddPerfect.FiveThirdsNineLargePrime
public import OddPerfect.FiveThirdsSupportCount
public import OddPerfect.FiveThirdsIntervalInput
import all OddPerfect.FiveThirdsIntervalInput
import OddPerfect.IndexSieveCore
import Mathlib.Tactic.NormNum.Prime

/-!
# Three forced divisors of the length-29 geometric sum at 251

BRANCH_MAP: A1.
Closure: Exclude candidates with at most thirteen distinct prime divisors whenever 29 divides the exponent length at 251.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

set_option maxRecDepth 6000

private abbrev forced251 : Finset ℕ := {59, 131, 251, 21491, 174407, 30838253}
private abbrev target251 : ℚ := 2950753 / 2815321
private abbrev h4 (p : ℕ) := componentAbundancy p 4
private abbrev L := primeAbundancyLimit
private def lower251 : ℚ := forced251.prod h4
private def upper251 : ℚ := forced251.prod L * L (10^31)

private theorem h4pos (p : ℕ) : 0 ≤ h4 p := zero_le_one.trans (one_le_componentAbundancy p 4)
private theorem Lpos (p : ℕ) : 0 ≤ L p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem forced_subset_251 {u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hlen : 29 ∣ u.factorization 251 + 1) : forced251 ⊆ u.primeFactors := by
  have hp : 251 ∈ u.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨by norm_num, Nat.dvd_of_factorization_pos ?_,hu⟩
    have := Nat.le_of_dvd (Nat.succ_pos _) hlen
    omega
  have chain : sigma 1 (251^28) ∣ sigma 1 u := by
    apply (sigma_dvd_of_length_dvd (by norm_num : Nat.Prime 251) (by decide : 0<29) hlen).trans
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hu]
    exact dvd_prod_of_mem _ hp
  have force {q : ℕ} (prime : q.Prime) (huge : ¬q ∣ 13*61^3)
      (factor : q ∣ ∑ i ∈ range 29, 251^i) : q ∈ u.primeFactors := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 251)] at chain
    exact Nat.mem_primeFactors.mpr ⟨prime,(prime.dvd_mul.mp
      (h ▸ dvd_mul_of_dvd_right (factor.trans chain) (131*21491))).resolve_left huge,hu⟩
  obtain ⟨h131,hr⟩ := FiveThirdsCofactor.residual_forced_primes h
  intro p hmem
  simp only [forced251,mem_insert,mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact force (by decide) (by decide) (by decide +kernel)
  · exact Nat.mem_primeFactors.mpr ⟨by decide,h131,hu⟩
  · exact hp
  · exact Nat.mem_primeFactors.mpr ⟨by norm_num,hr,hu⟩
  · exact force (by norm_num) (by decide) (by decide +kernel)
  · exact force (by norm_num) (by decide) (by decide +kernel)

private theorem component251_floor {u p : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hp : p ∈ u.primeFactors) : h4 p ≤ componentAbundancy p (u.factorization p) := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have even := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq p prime)
  have nonzero := prime.factorization_pos_of_dvd hu (Nat.dvd_of_mem_primeFactors hp)
  have len := three_not_dvd_residual_length hu h hs hp
  exact (componentAbundancy_strictMono prime.pos).monotone (by omega)

private theorem product_interval_251 {u P : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hS : forced251 ⊆ u.primeFactors) (hP : P ∈ u.primeFactors) (hbig : 10^31<P) :
    let F := u.primeFactors \ insert P forced251
    lower251 * F.prod h4 ≤ target251 ∧ target251 ≤ upper251 * F.prod L := by
  let f := fun p => componentAbundancy p (u.factorization p)
  have hres : insert P forced251 ⊆ u.primeFactors := insert_subset hP hS
  have out : P ∉ forced251 := by simp only [forced251,mem_insert,mem_singleton]; omega
  have eqn := exact_product hu h
  rw [← prod_sdiff (f:=f) hres, prod_insert out] at eqn
  let F := u.primeFactors \ insert P forced251
  change F.prod f * (f P * forced251.prod f) = target251 at eqn
  have floor {p : ℕ} (hp : p ∈ u.primeFactors) : h4 p ≤ f p :=
    component251_floor hu hsq h hs hp
  have ceil {p : ℕ} (hp : p ∈ u.primeFactors) : f p ≤ L p := by
    have gt := (Nat.prime_of_mem_primeFactors hp).one_lt
    simpa [f,primeAbundancyLimit,Nat.cast_sub gt.le] using
      (componentAbundancy_lt_limit gt (u.factorization p)).le
  have fn (p : ℕ) : 0 ≤ f p := zero_le_one.trans (one_le_componentAbundancy _ _)
  have lo {t : Finset ℕ} (ht : t ⊆ u.primeFactors) :
      t.prod h4 ≤ t.prod f := prod_le_prod₀ (fun p _ => h4pos p) (fun p hp => floor (ht hp))
  have hi {t : Finset ℕ} (ht : t ⊆ u.primeFactors) :
      t.prod f ≤ t.prod L := prod_le_prod₀ (fun p _ => fn p) (fun p hp => ceil (ht hp))
  have hF : F ⊆ u.primeFactors := sdiff_subset
  have lp := one_le_componentAbundancy P (u.factorization P)
  have up := (ceil hP).trans (primeAbundancyLimit_antitone (by decide) hbig.le)
  change lower251 * F.prod h4 ≤ target251 ∧ target251 ≤ upper251 * F.prod L
  constructor
  · rw [← eqn]
    calc
      _ = F.prod h4 * (1 * forced251.prod h4) := by simp [lower251,mul_comm]
      _ ≤ _ := mul_le_mul (lo hF) (mul_le_mul lp (lo hS) (prod_nonneg (fun p _ => h4pos p)) (fn P))
        (by simpa using prod_nonneg (s:=forced251) (fun p _ => h4pos p)) (prod_nonneg (fun p _ => fn p))
  · rw [← eqn]
    calc
      _ ≤ F.prod L * (L (10^31) * forced251.prod L) :=
        mul_le_mul (hi hF) (mul_le_mul up (hi hS) (prod_nonneg (fun p _ => fn p)) (Lpos _))
          (mul_nonneg (fn P) (prod_nonneg (fun p _ => fn p))) (prod_nonneg (fun p _ => Lpos p))
      _ = _ := by dsimp only [upper251]; ring

private def endpoint251 (a : ℕ) :=
  if a=71 then 250 else if a=83 then 165 else if a=89 then 145 else if a=101 then 121 else 114

private theorem caps251 : ∀ a ∈ [71,83,89,101,107],
    upper251 * L a * L (endpoint251 a + 1) < target251 ∧
      target251 < lower251 * h4 a * h4 (endpoint251 a) := by decide +kernel

private theorem tail_impossible251 {F : Finset ℕ} (count : F.card ≤ 2)
    (allowed : ∀ p ∈ F, p.Prime ∧ p%3=2 ∧ p ≠ 59)
    (lo : lower251 * F.prod h4 ≤ target251) (hi : target251 ≤ upper251 * F.prod L) : False := by
  have Dl : 0 ≤ lower251 := by decide +kernel
  have Ul : 0 ≤ upper251 := by decide +kernel
  have min71 (p : ℕ) (hp : p ∈ F) : 71 ≤ p := by
    obtain ⟨prime,res,not59⟩ := allowed p hp
    have gt53 : 53 < p := by
      by_contra! le
      have lower := (componentAbundancy_antitone prime.pos le 4).trans
        (show h4 p ≤ F.prod h4 from by
          have sub : {p} ⊆ F := singleton_subset_iff.mpr hp
          simpa using prod_le_prod_of_subset_of_one_le₀ (f:=h4) sub
            (fun q _ => h4pos q) (fun q _ _ => one_le_componentAbundancy q 4))
      exact (by decide +kernel : target251 < lower251 * h4 53).not_ge
        ((mul_le_mul_of_nonneg_left lower Dl).trans lo)
    have smalltab : ∀ i : Fin 71, 53 < i.val → i.val.Prime → i.val%3=2 → i.val=59 := by decide +kernel
    by_contra! lt
    exact not59 (smalltab ⟨p,lt⟩ gt53 prime res)
  have prodlim : F.prod L ≤ L 71 ^ F.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun p _ => Lpos p)
      (fun p hp => primeAbundancyLimit_antitone (by decide) (min71 p hp))
  have two : F.card = 2 := by
    by_contra! ne
    have bound : L 71 ^ F.card ≤ L 71 := by
      rcases (show F.card=0 ∨ F.card=1 by omega) with hh|hh <;> rw [hh] <;> decide +kernel
    exact (by decide +kernel : upper251 * L 71 < target251).not_ge
      (hi.trans (mul_le_mul_of_nonneg_left (prodlim.trans bound) Ul))
  obtain ⟨x,y,ne,eqn⟩ := card_eq_two.mp two
  have shape : ∃ a b, a < b ∧ F = {a,b} := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨x,y,lt,eqn⟩
    · exact ⟨y,x,gt,by rw [eqn,Finset.pair_comm]⟩
  obtain ⟨a,b,ab,rfl⟩ := shape
  have am := min71 a (by simp)
  have prime := (allowed a (by simp)).1
  have residue := (allowed a (by simp)).2.1
  simp only [prod_insert (by simpa using ab.ne : a ∉ ({b} : Finset ℕ)),prod_singleton] at lo hi
  rw [← mul_assoc] at lo hi
  have upperA : a < 113 := by
    by_contra! le
    have h1 := primeAbundancyLimit_antitone (by decide : 1<113) le
    have h2 := primeAbundancyLimit_antitone (by decide : 1<113) (le.trans ab.le)
    exact (by decide +kernel : upper251 * L 113 * L 113 < target251).not_ge
      (hi.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 Ul) h2 (Lpos _) (mul_nonneg Ul (Lpos _))))
  have cases : ∀ i : Fin 113, 71 ≤ i.val → i.val.Prime → i.val%3=2 →
      i.val ∈ [71,83,89,101,107] := by decide +kernel
  have mem := cases ⟨a,upperA⟩ am prime residue
  obtain ⟨small,large⟩ := caps251 a mem
  have cap : b ≤ endpoint251 a := by
    by_contra! beyond
    have ep : 1 < endpoint251 a + 1 := by unfold endpoint251; split_ifs <;> decide
    have bound := primeAbundancyLimit_antitone ep beyond
    exact small.not_ge (hi.trans (mul_le_mul_of_nonneg_left bound (mul_nonneg Ul (Lpos a))))
  have proj := componentAbundancy_antitone (allowed b (by simp)).1.pos cap 4
  exact large.not_ge ((mul_le_mul_of_nonneg_left proj (mul_nonneg Dl (h4pos a))).trans lo)

/-- The length-29 divisors at 251 and the exact residual product require ten residual primes. -/
theorem residual_251_length29_card {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (hlen : 29 ∣ u.factorization 251 + 1) : 10 ≤ u.primeFactors.card := by
  by_contra! low
  obtain ⟨P,hP,hbig⟩ := residual_prime_gt_ten_pow_thirty_one hu hsq h hs (by omega)
  have sub := forced_subset_251 hu h hlen
  let F := u.primeFactors \ insert P forced251
  have hres : insert P forced251 ⊆ u.primeFactors := insert_subset hP sub
  have out : P ∉ forced251 := by simp only [forced251,mem_insert,mem_singleton]; omega
  have count : F.card ≤ 2 := by
    dsimp only [F]
    rw [card_sdiff_of_subset hres,card_insert_of_notMem out,show forced251.card=6 by decide]
    omega
  obtain ⟨lo,hi⟩ := product_interval_251 hu hsq h hs sub hP hbig
  apply tail_impossible251 (F:=F) count _ lo hi
  intro p hp
  obtain ⟨mem,away⟩ := mem_sdiff.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors mem, hs p mem, by rintro rfl; exact away (by simp [forced251])⟩

/-- At arbitrary support size, the exceptional exponent 28 is impossible when any residual
prime is at most 53. In particular this includes all residual supports containing 29 and 251. -/
theorem residual_251_exponent_ge_thirty_of_small_prime {u p : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2)
    (h251 : 251 ∣ u) (hp : p ∈ u.primeFactors) (small : p ≤ 53) : 30 ≤ u.factorization 251 := by
  rcases residual_251_exponent_gap hu hsq h hs h251 with e|large
  · exfalso
    have len : 29 ∣ u.factorization 251 + 1 := by
      simpa only [e] using (by decide : 29 ∣ 28 + 1)
    have S := forced_subset_251 hu h len
    have minS : ∀ q ∈ forced251, 53 < q := by decide +kernel
    have out : p ∉ forced251 := fun mem => (minS p mem).not_ge small
    have sub : insert p forced251 ⊆ u.primeFactors := insert_subset hp S
    have h1 : (insert p forced251).prod h4 ≤ u.primeFactors.prod h4 :=
      prod_le_prod_of_subset_of_one_le₀ sub (fun q _ => h4pos q)
        (fun q _ _ => one_le_componentAbundancy q 4)
    rw [prod_insert out] at h1
    have h2 : u.primeFactors.prod h4 ≤ u.primeFactors.prod
        (fun q => componentAbundancy q (u.factorization q)) :=
      prod_le_prod₀ (fun q _ => h4pos q) (fun q hq => component251_floor hu hsq h hs hq)
    have h3 := componentAbundancy_antitone (Nat.prime_of_mem_primeFactors hp).pos small 4
    have nonneg : 0 ≤ forced251.prod h4 := prod_nonneg (fun q _ => h4pos q)
    have threshold : target251 < h4 53 * forced251.prod h4 := by decide +kernel
    exact threshold.not_ge (((mul_le_mul_of_nonneg_right h3 nonneg).trans h1).trans
      (h2.trans_eq (exact_product hu h)))
  · exact large

private theorem factorization251_transfer {d u : ℕ} (hu : u ≠ 0)
    (eqn : d = 3^2*13^2*61^4*u) : d.factorization 251 = u.factorization 251 := by
  simp only [eqn, Nat.factorization_mul (by decide : (3^2*13^2*61^4 : ℕ) ≠ 0) hu, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬251 ∣ 3^2*13^2*61^4), zero_add]

/-- At least fourteen distinct prime divisors in the original odd perfect number. -/
theorem five_thirds_fourth_card_ge_fourteen_of_251_length29 {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (he : d.factorization 61=4) (hlen : 29 ∣ d.factorization 251+1) :
    14 ≤ (5*d).primeFactors.card := by
  obtain ⟨u,hu,hsq,balance,support,eqn,card⟩ := five_thirds_fourth_support_card hd h hc he
  have same := factorization251_transfer hu.ne' eqn
  rw [same] at hlen
  have lower := residual_251_length29_card hu.ne' hsq balance support hlen
  omega

/-- Every exact-four candidate with at most thirteen distinct prime divisors and with 251
present has at least thirty copies of 251. -/
theorem five_thirds_fourth_251_exponent_ge_thirty_of_card_le_thirteen {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (he : d.factorization 61=4) (bound : (5*d).primeFactors.card ≤ 13) (hp : 251 ∣ d) :
    30 ≤ d.factorization 251 := by
  obtain ⟨u,hu,hsq,balance,support,eqn,card⟩ := five_thirds_fourth_support_card hd h hc he
  have same := factorization251_transfer hu.ne' eqn
  have pos := (by norm_num : Nat.Prime 251).factorization_pos_of_dvd hd.ne' hp
  rw [same] at pos ⊢
  rcases residual_251_exponent_gap hu.ne' hsq balance support (Nat.dvd_of_factorization_pos pos.ne') with e|large
  · have len : 29 ∣ d.factorization 251 + 1 := by
      simpa only [same, e] using (by decide : 29 ∣ 28 + 1)
    have enough := five_thirds_fourth_card_ge_fourteen_of_251_length29 hd h hc he len
    exact (Nat.not_succ_le_self 13 (enough.trans bound)).elim
  · exact large

end OddPerfect.FiveThirds
