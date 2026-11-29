module

public import OddPerfect.FiveThirdsCofactor
import OddPerfect.PartialAbundancy
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Proper prefixes of the 65/61 cofactor product

BRANCH_MAP: A1.
Closure: Show that every proper prefix of the geometric product has a
nonzero integer gap, allowing the cofactor to be bounded from its support.
-/

public section
namespace OddPerfect.FiveThirds.PrefixGap
open ArithmeticFunction Finset

/-- One index opens each prime component and one completes it. -/
@[expose] def indices (v : ℕ) : Finset (ℕ ⊕ ℕ) := v.primeFactors.disjSum v.primeFactors

@[expose] def label (v : ℕ) : ℕ ⊕ ℕ → ℕ :=
  Sum.elim id (fun p => p^(v.factorization p+1))

@[expose] def numer (v : ℕ) : ℕ ⊕ ℕ → ℕ :=
  Sum.elim id (fun p => p^(v.factorization p+1)-1)

@[expose] def denom (v : ℕ) : ℕ ⊕ ℕ → ℕ :=
  Sum.elim (fun p => p-1) (fun p => p^(v.factorization p+1))

private abbrev power (v p : ℕ) := p^v.factorization p
private abbrev output (v p : ℕ) := sigma 1 (power v p)
private abbrev close (v p : ℕ) := p^(v.factorization p+1)

/-- Completing a component cancels the shared base and predecessor in its
two labels, leaving the actual divisor sum over the prime power. -/
private theorem cancel {v : ℕ} (l c : Finset ℕ) (contained : c ⊆ l)
    (support : c ⊆ v.primeFactors) :
    61 * (l.disjSum c).prod (numer v) = 65 * (l.disjSum c).prod (denom v) ↔
    61 * (c.prod (output v) * (l \ c).prod id) =
      65 * (c.prod (power v) * (l \ c).prod (fun p => p-1)) := by
  let pred := fun p : ℕ => p-1
  let common := c.prod id * c.prod pred
  have pos : 0 < common := mul_pos
    (prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (support hp)).pos)
    (prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors (support hp)).one_lt)
  have geom : (∏ p ∈ c, (close v p-1)) = c.prod (output v) * c.prod pred := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors (support hp)
    change p^(v.factorization p+1)-1 = sigma 1 (p^v.factorization p)*(p-1)
    rw [sigma_one_apply_prime_pow prime, geom_sum_mul_of_one_le prime.one_lt.le]
  have powers : c.prod (close v) = c.prod (power v)*c.prod id := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun p _ => pow_succ p _)
  have n : (l.disjSum c).prod (numer v) = (c.prod (output v)*(l \ c).prod id)*common := by
    simp only [numer,prod_disjSum,Sum.elim_inl,Sum.elim_inr]
    change l.prod id * (∏ p ∈ c, (close v p-1)) = _
    rw [geom, ← prod_sdiff (f := id) contained]
    dsimp only [common]
    ring
  have d : (l.disjSum c).prod (denom v) = (c.prod (power v)*(l \ c).prod pred)*common := by
    simp only [denom,prod_disjSum,Sum.elim_inl,Sum.elim_inr]
    change l.prod pred * c.prod (close v) = _
    rw [powers, ← prod_sdiff (f := pred) contained]
    dsimp only [common]
    ring
  rw [n,d,← Nat.mul_assoc 61 _ common,← Nat.mul_assoc 65 _ common]
  exact Nat.mul_left_inj pos.ne'

/-- The full product of the paired labels has ratio 65/61. -/
theorem full {v : ℕ} (hv : 0 < v) (balance : 61*sigma 1 v = 65*v) :
    61*(indices v).prod (numer v) = 65*(indices v).prod (denom v) := by
  apply (cancel v.primeFactors v.primeFactors Subset.rfl Subset.rfl).mpr
  simp only [sdiff_self,bot_eq_empty,prod_empty,mul_one]
  rwa [show v.primeFactors.prod (output v) = sigma 1 v from
    ((isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hv.ne').symm,
    show v.primeFactors.prod (power v) = v from (Nat.prod_primeFactors_pow_factorization hv.ne').symm]

private theorem partial_gap {v : ℕ} (hv : 0 < v) (balance : 61*sigma 1 v = 65*v)
    {c o : Finset ℕ} (proper : c ⊂ v.primeFactors) (ordinary : o ⊆ v.primeFactors) :
    61*(c.prod (output v)*o.prod id) ≠ 65*(c.prod (power v)*o.prod (fun p => p-1)) := by
  obtain ⟨odd,square,_⟩ := FiveThirdsCofactor.cofactor_shape hv balance
  have comp {p : ℕ} (hp : p ∈ v.primeFactors) : 0 < power v p ∧ power v p < output v p := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have height := prime.factorization_pos_of_dvd hv.ne' (Nat.dvd_of_mem_primeFactors hp)
    have gt := one_lt_pow₀ prime.one_lt height.ne'
    exact ⟨gt.le,self_lt_sigma_of_one_lt gt⟩
  rcases o.eq_empty_or_nonempty with rfl | ⟨q,hq⟩
  · simp only [prod_empty,mul_one]
    let r := v.primeFactors \ c
    have ne : r.Nonempty := sdiff_nonempty.mpr proper.not_superset
    have lt : r.prod (power v) < r.prod (output v) := prod_lt_prod_of_nonempty₀
      (fun p hp => (comp (mem_sdiff.mp hp).1).1) (fun p hp => (comp (mem_sdiff.mp hp).1).2) ne
    have pf : r.prod (power v)*c.prod (power v) = v :=
      (prod_sdiff proper.subset).trans (Nat.prod_primeFactors_pow_factorization hv.ne').symm
    have pg : r.prod (output v)*c.prod (output v) = sigma 1 v := (prod_sdiff proper.subset).trans
      ((isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hv.ne').symm
    have pos := prod_pos (fun p hp => (comp (proper.subset hp)).1.trans (comp (proper.subset hp)).2)
    intro equal
    apply lt.ne
    apply Nat.eq_of_mul_eq_mul_left (mul_pos (by decide : 0<61) pos)
    calc
      (61*c.prod (output v))*r.prod (power v) = 65*(r.prod (power v)*c.prod (power v)) := by rw [equal]; ring
      _ = 61*(r.prod (output v)*c.prod (output v)) := by rw [pf,pg,balance]
      _ = _ := by ring
  · have primeOdd {p : ℕ} (hp : p ∈ v.primeFactors) : Odd p := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have oddSigma := (odd_sigma_iff_square_of_odd odd).mpr square
    have componentOdd {p : ℕ} (hp : p ∈ v.primeFactors) : Odd (output v p) := oddSigma.of_dvd_nat (by
      rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hv.ne']
      exact dvd_prod_of_mem _ hp)
    have left : Odd (61*(c.prod (output v)*o.prod id)) := (by decide : Odd 61).mul
      ((prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun p hp => componentOdd (proper.subset hp))).mul
       (prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun p hp => primeOdd (ordinary hp))))
    have evenPred : 2 ∣ q-1 := by have := Nat.odd_iff.mp (primeOdd (ordinary hq)); omega
    have evenProd := evenPred.trans (dvd_prod_of_mem (fun p => p-1) hq)
    intro equal
    apply left.not_two_dvd_nat
    rw [equal]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right evenProd _) _

/-- Every threshold that leaves a label unvisited has a nonzero product gap. -/
theorem gap {v : ℕ} (hv : 0<v) (balance : 61*sigma 1 v = 65*v) (t : ℕ)
    (hstill : ∃ i ∈ indices v, t < label v i) :
    61*((indices v).filter (fun i => label v i ≤ t)).prod (numer v) ≠
      65*((indices v).filter (fun i => label v i ≤ t)).prod (denom v) := by
  let l := v.primeFactors.filter (fun p => p ≤ t)
  let c := v.primeFactors.filter (fun p => close v p ≤ t)
  have base {p : ℕ} (hp : p ∈ v.primeFactors) : p ≤ close v p := by
    rw [close, pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  have sub : c ⊆ v.primeFactors := filter_subset _ _
  have contained : c ⊆ l := by
    intro p hp
    exact mem_filter.mpr ⟨sub hp,(base (sub hp)).trans (mem_filter.mp hp).2⟩
  have proper : c ⊂ v.primeFactors := by
    apply (ssubset_iff_of_subset sub).mpr
    obtain ⟨i,hi,gt⟩ := hstill
    cases i with
    | inl p =>
      have hp := inl_mem_disjSum.mp hi
      exact ⟨p,hp,fun hc => gt.not_ge ((base hp).trans (mem_filter.mp hc).2)⟩
    | inr p => exact ⟨p,inr_mem_disjSum.mp hi,fun hc => gt.not_ge (mem_filter.mp hc).2⟩
  have parts : (indices v).filter (fun i => label v i ≤ t) = l.disjSum c := by
    ext i
    refine Finset.mem_filter.trans ?_
    cases i with
    | inl p =>
      change (Sum.inl p ∈ v.primeFactors.disjSum v.primeFactors ∧ p ≤ t) ↔ Sum.inl p ∈ l.disjSum c
      rw [inl_mem_disjSum,inl_mem_disjSum]
      exact (Finset.mem_filter (p := fun q : ℕ => q ≤ t) (s := v.primeFactors) (a := p)).symm
    | inr p =>
      change (Sum.inr p ∈ v.primeFactors.disjSum v.primeFactors ∧ close v p ≤ t) ↔ Sum.inr p ∈ l.disjSum c
      rw [inr_mem_disjSum,inr_mem_disjSum]
      exact (Finset.mem_filter (p := fun q : ℕ => close v q ≤ t) (s := v.primeFactors) (a := p)).symm
  rw [parts]
  exact fun h => partial_gap hv balance proper (sdiff_subset.trans (filter_subset _ _))
    ((cancel l c contained sub).mp h)

end OddPerfect.FiveThirds.PrefixGap
