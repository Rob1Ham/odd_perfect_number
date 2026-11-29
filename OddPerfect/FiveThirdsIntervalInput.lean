module

public import OddPerfect.FiveThirdsReturnBudget
public import OddPerfect.SpoofAbundancy
public import OddPerfect.AbundancyLimit
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Converting the actual prime factors into input for an abundancy interval proof

BRANCH_MAP: A1.
Closure: every fourth-power residual cofactor with a large prime yields a sorted
list with strict numerical bounds on both sides of its exact product.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- Further primes after the two forced bases and one chosen large prime. -/
def freeBases (u P : ℕ) : List ℕ :=
  ((((u.primeFactors.erase 131).erase 21491).erase P).sort)

/-- Membership in this list refers to actual prime factors of the cofactor. -/
theorem mem_freeBases {p u P : ℕ} : p ∈ freeBases u P ↔
    p ∈ u.primeFactors ∧ p ≠ 131 ∧ p ≠ 21491 ∧ p ≠ P := by
  simp [freeBases, and_comm, and_left_comm, and_assoc]

theorem freeBases_sorted (u P : ℕ) : (freeBases u P).Pairwise (· < ·) :=
  (sortedLT_sort _).pairwise

private theorem residual_index {u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u) :
    (sigma 1 u : ℚ) / u = (2950753/2815321 : ℚ) := by
  rw [div_eq_div_iff (by exact_mod_cast hu) (by norm_num)]
  exact_mod_cast (show sigma 1 u * 2815321 = 2950753*u by
    rw [Nat.mul_comm (sigma 1 u)]; exact h)

/-- Every residual prime is at least 29. Already 131 times a prime at most
23 exceeds the allowed abundancy. -/
theorem residual_prime_ge_twenty_nine {u p : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hp : p ∈ u.primeFactors) : 29 ≤ p := by
  by_contra! hlt
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h131 : Nat.Prime 131 := by decide
  have hcop : p.Coprime 131 := (Nat.coprime_primes hprime h131).mpr (by omega)
  have hdiv := hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    (FiveThirdsCofactor.residual_forced_primes h).1
  have hidx := Nat.abundancyIndex_le_of_dvd hu hdiv
  simp only [Nat.abundancyIndex, ← sigma_one_apply] at hidx
  rw [residual_index hu h, isMultiplicative_sigma.map_mul_of_coprime hcop] at hidx
  have sig {n : ℕ} (hn : n.Prime) : sigma 1 n = n+1 := by
    simpa [sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) hn
  rw [sig hprime,sig h131] at hidx
  have hp0 := hprime.pos
  have hlt' : p ≤ 23 := by
    by_contra! H
    interval_cases p <;> norm_num at hprime
  push_cast at hidx
  have hpos : (0:ℚ) < (p:ℚ)*131 := by positivity
  have hcross := (div_le_div_iff₀ hpos (by norm_num)).mp hidx
  have hq : (p:ℚ) ≤ 23 := by exact_mod_cast hlt'
  linarith

/-- The residues, exponent restrictions and forbidden factor 5 for the
components passed to the interval checker. -/
theorem freeBases_admissible {u P : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) :
    ∀ p ∈ freeBases u P, 29 ≤ p ∧ p.Prime ∧ p%6=5 ∧ p≠131 ∧ p≠21491 ∧
      4 ≤ u.factorization p ∧ (u.factorization p%6=0 ∨ u.factorization p%6=4) ∧
      ¬(p%5=1 ∧ 5 ∣ u.factorization p+1) := by
  intro p hlist
  obtain ⟨hp, hn, hr, _⟩ := mem_freeBases.mp hlist
  have prime := Nat.prime_of_mem_primeFactors hp
  have low := residual_prime_ge_twenty_nine hu h hp
  have odd := prime.odd_of_ne_two (by omega)
  have even := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq p prime)
  have hlen := three_not_dvd_residual_length hu h hs hp
  have hpos := prime.factorization_pos_of_dvd hu (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨low,prime,by have := Nat.odd_iff.mp odd; have := hs p hp; omega,hn,hr,
    by omega,by omega,?_⟩
  rintro ⟨h5,hL⟩
  have h5p : Nat.Prime 5 := by decide
  have hw := sigma_factorization_of_dvd_pred (a := u.factorization p) h5p (by decide) prime
    (show 5 ∣ p-1 by omega)
  have hd := h5p.factorization_pos_of_dvd (Nat.succ_ne_zero _) hL
  have hc : 5 ∣ sigma 1 (p^u.factorization p) := Nat.dvd_of_factorization_pos (hw ▸ hd.ne')
  apply residual_five_not_dvd_sigma hu h
  rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu]
  exact hc.trans (dvd_prod_of_mem _ hp)

/-- A prime outside the numerator which lies below the least allowed base,
or is one modulo three, cannot occur in any component divisor sum. -/
theorem residual_no_forbidden_output {u p q a : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hs : ∀ z ∈ u.primeFactors, z%3=2) (ha : ∀ z ∈ u.primeFactors, a ≤ z)
    (hp : p ∈ u.primeFactors) (hq : q.Prime) (h13 : q≠13) (h61 : q≠61)
    (hbad : q<a ∨ q%3=1) : ¬q ∣ sigma 1 (p^u.factorization p) := by
  intro hd
  have hout : q ∣ sigma 1 u := by
    rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu]
    exact hd.trans (dvd_prod_of_mem _ hp)
  have hnum : ¬q ∣ 13*61^3 := by
    rintro hqnum
    rcases hq.dvd_mul.mp hqnum with H | H
    · exact h13 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp H)
    · exact h61 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow H))
  have hqu := (hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hout (131*21491))).resolve_left hnum
  have hm := Nat.mem_primeFactors.mpr ⟨hq,hqu,hu⟩
  have := hs q hm
  have := ha q hm
  omega

/-- If a list component is 83, exponent four would force the forbidden prime 48037081. -/
theorem residual_eighty_three_not_four {u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hp : 83 ∈ u.primeFactors) : u.factorization 83 ≠ 4 := by
  intro he
  have bad := residual_forbids_component_divisor hu h hs hp (by norm_num : Nat.Prime 48037081)
    (by decide) (by decide)
  rw [he,sigma_one_apply_prime_pow (by decide : Nat.Prime 83)] at bad
  exact bad (by decide)

private theorem exact_product {u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u) :
    (∏ p ∈ u.primeFactors, componentAbundancy p (u.factorization p)) = (2950753/2815321 : ℚ) := by
  rw [← residual_index hu h]
  have each (p : ℕ) (hp : p ∈ u.primeFactors) :
      componentAbundancy p (u.factorization p) =
        (sigma 1 (p ^ u.factorization p) : ℚ) / (p^u.factorization p : ℕ) := by
    rw [componentAbundancy_eq (Nat.prime_of_mem_primeFactors hp).pos,
      sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.cast_pow]
  have hp : (∏ p ∈ u.primeFactors, sigma 1 (p^u.factorization p)) = sigma 1 u :=
    ((isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu).symm
  rw [prod_congr rfl each,prod_div_distrib,← Nat.cast_prod,← Nat.cast_prod,
    ← Nat.prod_primeFactors_pow_factorization hu,
    hp]

/-- The free list has exactly three fewer entries than the full support. -/
theorem freeBases_length {u P : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hp : P ∈ u.primeFactors) (hbig : 21491 < P) :
    (freeBases u P).length + 3 = u.primeFactors.card := by
  obtain ⟨h1,h2⟩ := FiveThirdsCofactor.residual_forced_primes h
  have h131 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 131),h1,hu⟩
  have hr : 21491 ∈ u.primeFactors.erase 131 :=
    mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,h2,hu⟩⟩
  have hP : P ∈ (u.primeFactors.erase 131).erase 21491 := mem_erase.mpr
    ⟨by omega,mem_erase.mpr ⟨by omega,hp⟩⟩
  simp only [freeBases,length_sort]
  have := card_erase_add_one hP
  have := card_erase_add_one hr
  have := card_erase_add_one h131
  omega

private theorem product_bounds_at {u P C a : ℕ} (ha : a ≤ 30) (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P ∈ u.primeFactors)
    (hC : 21491 < C) (hbig : C < P) :
    let prod := ((freeBases u P).map (fun p => componentAbundancy p (u.factorization p))).prod
    componentAbundancy 131 a * componentAbundancy 21491 28 * prod < (2950753/2815321 : ℚ) ∧
    (2950753/2815321 : ℚ) < primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit C * prod := by
  let f := fun p => componentAbundancy p (u.factorization p)
  let F := ((u.primeFactors.erase 131).erase 21491).erase P
  have hsort : ((freeBases u P).map f).prod = F.prod f :=
    ((F.sort_perm_toList (· ≤ ·)).map f).prod_eq.trans (prod_map_toList F f)
  obtain ⟨d1,d2⟩ := FiveThirdsCofactor.residual_forced_primes h
  have h131 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 131),d1,hu⟩
  have hr : 21491 ∈ u.primeFactors.erase 131 :=
    mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,d2,hu⟩⟩
  have hp : P ∈ (u.primeFactors.erase 131).erase 21491 := mem_erase.mpr
    ⟨by omega,mem_erase.mpr ⟨by omega,hP⟩⟩
  have heq := exact_product hu h
  change u.primeFactors.prod f = _ at heq
  rw [← mul_prod_erase _ f h131, ← mul_prod_erase _ f hr, ← mul_prod_erase _ f hp] at heq
  change _ * (_ * (_ * F.prod f)) = _ at heq
  dsimp only
  change _ * ((freeBases u P).map f).prod < _ ∧ _ < _ * ((freeBases u P).map f).prod
  rw [hsort,← heq]
  have hprod : 0 < F.prod f := prod_pos fun p _ => zero_lt_one.trans_le (one_le_componentAbundancy _ _)
  obtain ⟨haForced,hb⟩ := residual_forced_exponent_bounds hu hsq h hs
  have hlo₁ := (componentAbundancy_strictMono (by decide : 0 < 131)).monotone (ha.trans haForced)
  have hlo₂ := (componentAbundancy_strictMono (by decide : 0 < 21491)).monotone hb
  have fpos (p : ℕ) : 0 < f p := zero_lt_one.trans_le (one_le_componentAbundancy _ _)
  have hphi : 1 < f P := by
    have hpnt := (Nat.prime_of_mem_primeFactors hP).factorization_pos_of_dvd hu (Nat.dvd_of_mem_primeFactors hP)
    have := componentAbundancy_strictMono (Nat.prime_of_mem_primeFactors hP).pos hpnt
    simpa [f,componentAbundancy] using this
  have hupper {p : ℕ} (hp : 1<p) : f p < primeAbundancyLimit p := by
    simpa [f,primeAbundancyLimit,Nat.cast_sub hp.le] using componentAbundancy_lt_limit hp (u.factorization p)
  have h1 := hupper (by decide : 1<131)
  have h2 := hupper (by decide : 1<21491)
  have h3 := (hupper (p := P) (by omega)).trans_le (primeAbundancyLimit_antitone (p := C) (by omega) hbig.le)
  constructor
  · calc
      _ ≤ f 131 * f 21491 * F.prod f := mul_le_mul_of_nonneg_right
        (mul_le_mul hlo₁ hlo₂ (zero_le_one.trans (one_le_componentAbundancy _ _)) (fpos _).le) hprod.le
      _ < f 131 * f 21491 * (f P * F.prod f) := by
        exact mul_lt_mul_of_pos_left ((lt_mul_iff_one_lt_left hprod).mpr hphi) (mul_pos (fpos _) (fpos _))
      _ = _ := by ring
  · calc
      _ = f 131 * f 21491 * f P * F.prod f := by ring
      _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos'
        (mul_lt_mul_of_pos h1 h2 (fpos _) ((fpos _).trans h2)) h3 (fpos _)
        (mul_pos ((fpos _).trans h1) ((fpos _).trans h2))) hprod

/-- Strict bounds. The lower comparison discards the contribution of the
large prime, whose actual component has abundancy strictly above one. -/
theorem freeBases_product_bounds {u P C : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P ∈ u.primeFactors)
    (hC : 21491 < C) (hbig : C < P) :
    let prod := ((freeBases u P).map (fun p => componentAbundancy p (u.factorization p))).prod
    componentAbundancy 131 10 * componentAbundancy 21491 28 * prod < (2950753/2815321 : ℚ) ∧
    (2950753/2815321 : ℚ) < primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit C * prod :=
  product_bounds_at (by decide) hu hsq h hs hP hC hbig

theorem freeBases_product_bounds_sixteen {u P C : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) (hP : P ∈ u.primeFactors)
    (hC : 21491 < C) (hbig : C < P) :
    let prod := ((freeBases u P).map (fun p => componentAbundancy p (u.factorization p))).prod
    componentAbundancy 131 16 * componentAbundancy 21491 28 * prod < (2950753/2815321 : ℚ) ∧
    (2950753/2815321 : ℚ) < primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit C * prod :=
  product_bounds_at (by decide) hu hsq h hs hP hC hbig

end OddPerfect.FiveThirds
