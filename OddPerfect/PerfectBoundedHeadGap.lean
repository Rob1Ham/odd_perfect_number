module

public import OddPerfect.TothAbundancy
public import Mathlib.Basic.Real.Basic
public import OddPerfect.PerfectBoundedLabelGap
import all OddPerfect.SpoofFiniteness
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A uniform abundancy gap for every proper head of bounded cardinality

BRANCH_MAP: ROOT. Bound the Kth selected prime for fixed K and a fixed number
of exceptions using a uniform gap for the proper head.

The head carries every selected prime's full power. At any label cutoff its
completed components still form a proper subset of the full number's support.
The partial-abundancy inequality therefore excludes equality even after the last
label of the head has been reached.
-/

public section
namespace OddPerfect
open Finset ArithmeticFunction

private theorem component_adjacent_ratio {p : ℕ} (hp : 1<p) (e : ℕ) :
    ((p:ℚ)*((p^(e+1)-1 : ℕ):ℚ)) /
      (((p-1 : ℕ):ℚ)*((p^(e+1) : ℕ):ℚ)) = componentAbundancy p e := by
  have geom : p^(e+1)-1 = (∑ j∈range (e+1),p^j)*(p-1) := by
    have h := geom_sum_mul_add (p-1) (e+1)
    rw [Nat.sub_add_cancel hp.le] at h
    omega
  have den : ((p-1:ℕ):ℚ)≠0 := by exact_mod_cast (Nat.sub_pos_of_lt hp).ne'
  have pn : (p:ℚ)≠0 := by exact_mod_cast (zero_lt_one.trans hp).ne'
  rw [geom, componentAbundancy_eq hp.le, pow_succ]
  simp only [Nat.cast_mul, Nat.cast_pow]
  field_simp [den,pn]

private theorem bounded_head_labels {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (H : Finset ℕ) (hproper : H ⊂ N.primeFactors) :
    ∃ (s : Finset (ℕ ⊕ ℕ)) (label a b : ℕ ⊕ ℕ → ℕ),
      s.card=2*H.card ∧
      (∀ i∈s, 1<label i ∧ ((a i=label i ∧ b i=label i-1) ∨
        (a i=label i-1 ∧ b i=label i))) ∧
      (∀ t:ℕ, (s.filter (fun i => label i≤t)).prod a ≠
        2*(s.filter (fun i => label i≤t)).prod b) ∧
      ((s.prod a:ℕ):ℚ)/(s.prod b:ℕ)=∏ p∈H, componentAbundancy p (N.factorization p) := by
  let e := fun p => N.factorization p
  let close := closingLabel id e
  let s := H.disjSum H
  let label : ℕ ⊕ ℕ → ℕ := Sum.elim id close
  let a : ℕ ⊕ ℕ → ℕ := Sum.elim id (fun p => close p-1)
  let b : ℕ ⊕ ℕ → ℕ := Sum.elim (fun p => p-1) close
  have prime (p : ℕ) (hp : p∈H) := Nat.prime_of_mem_primeFactors (hproper.subset hp)
  have base (p : ℕ) (hp : p∈H) : p≤close p := base_le_label id e _ (prime p hp).one_lt
  refine ⟨s,label,a,b,by simp [s,two_mul],?_,?_,?_⟩
  · intro i hi
    cases i with
    | inl p => exact ⟨(prime p (inl_mem_disjSum.mp hi)).one_lt,Or.inl ⟨rfl,rfl⟩⟩
    | inr p =>
      have hp := inr_mem_disjSum.mp hi
      exact ⟨(prime p hp).one_lt.trans_le (base p hp),Or.inr ⟨rfl,rfl⟩⟩
  · intro t eq
    let l := H.filter (fun p => p≤t)
    let c := H.filter (fun p => close p≤t)
    have hcl : c ⊆ l := by
      intro p hp
      have pair := mem_filter.mp hp
      exact mem_filter.mpr ⟨pair.1,(base p pair.1).trans pair.2⟩
    have cs : c ⊆ H := filter_subset _ _
    have proper : c ⊂ N.primeFactors := lt_of_le_of_lt cs hproper
    have os : l \ c ⊆ N.primeFactors := sdiff_subset.trans ((filter_subset _ _).trans hproper.subset)
    have cut : s.filter (fun i => label i≤t) = l.disjSum c := by
      ext i
      cases i <;> simp [l,c,s,label]
    rw [cut] at eq
    simp only [a,b,prod_disjSum,Sum.elim_inl,Sum.elim_inr] at eq
    have geom := (prefix_balance_iff id e l c hcl
      (fun p hp => (prime p (cs hp)).one_lt)).mp eq
    have sums : (∏ p∈c, sigma 1 (p^N.factorization p)) =
        ∏ p∈c, ∑ j∈range (e p+1),p^j := by
      exact prod_congr rfl (fun p hp => sigma_one_apply_prime_pow (prime p (cs hp)))
    apply partial_abundancy_ne_two ho hN c (l\c) proper os
    rw [sums]
    exact geom
  · simp only [s,a,b,prod_disjSum,Sum.elim_inl,Sum.elim_inr,
      ← prod_mul_distrib, Nat.cast_prod, ← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    simpa only [Nat.cast_mul,close,closingLabel,id_eq,e] using
      component_adjacent_ratio (prime p hp).one_lt (N.factorization p)

private theorem bounded_head_index_le_two {N : ℕ} (hN : N.Perfect) (H : Finset ℕ)
    (hH : H ⊆ N.primeFactors) : (∏p∈H,componentAbundancy p (N.factorization p))≤2 := by
  have hsig : sigma 1 N=2*N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN
  calc _ ≤ ∏p∈N.primeFactors,componentAbundancy p (N.factorization p) :=
         prod_le_prod_of_subset_of_one_le₀ hH
           (fun p _ => zero_le_one.trans (one_le_componentAbundancy p _))
           (fun p _ _ => one_le_componentAbundancy p _)
       _ = _ := by
         rw [← Toth.sigma_ratio_product hN.2, hsig]
         push_cast
         field_simp [show (N:ℚ) ≠ 0 by exact_mod_cast hN.2.ne']


/-- A bounded number of full prime components in any proper subproduct of an
odd perfect number leaves a common positive rational gap below two. -/
theorem bounded_proper_head_gap_rat (k : ℕ) :
    ∃ δ : ℚ, 0<δ ∧ ∀ {N:ℕ}, Odd N → N.Perfect → ∀ H:Finset ℕ,
      H ⊂ N.primeFactors → H.card≤k →
        (∏p∈H,componentAbundancy p (N.factorization p)) ≤ 2-δ := by
  obtain ⟨δ,pos,cap⟩ := bounded_adjacent_label_gap (2*k)
  refine ⟨δ,pos,?_⟩
  intro N ho hN H proper size
  obtain ⟨s,label,a,b,card,pairs,prefixes,ratio⟩ := bounded_head_labels ho hN H proper
  have hc : s.card≤2*k := card.trans_le (Nat.mul_le_mul_left 2 size)
  have sep := cap s label a b hc pairs prefixes
  rw [ratio,abs_of_nonpos (sub_nonpos.mpr (bounded_head_index_le_two hN H proper.subset))] at sep
  linarith

/-- Real-valued form of the uniform gap, for use with reciprocal and product
bounds on the complementary prime components. -/
theorem bounded_proper_head_gap (k : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ {N:ℕ}, Odd N → N.Perfect → ∀ H:Finset ℕ,
      H ⊂ N.primeFactors → H.card≤k →
        (∏p∈H,(componentAbundancy p (N.factorization p):ℝ)) ≤ 2-δ := by
  obtain ⟨δ,pos,cap⟩ := bounded_proper_head_gap_rat k
  refine ⟨(δ:ℝ),by exact_mod_cast pos,?_⟩
  intro N ho hN H proper size
  have lift := (Rat.cast_le (K:=ℝ)).mpr (cap ho hN H proper size)
  simpa [Rat.cast_prod] using lift

end OddPerfect
