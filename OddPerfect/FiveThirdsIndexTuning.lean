module

public import OddPerfect.SpoofAbundancy
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Approaching the five-thirds index with prime squares in one progression

Refute the conjunction of a fixed-modulus balance test and any fixed index
gap as an exclusion in the cap-two shape. This module selects the finite
square tail using growth of prime products in a prescribed progression.
-/

public section

namespace OddPerfect.FiveThirds

open Finset

private theorem select_crossing {I L T : ℚ} (seed : I<T) (P : Finset ℕ) (f : ℕ→ℚ)
    (pos : ∀ q∈P,0≤f q) (step : ∀ q∈P,L*f q<T) (cross : L<I*(∏ q∈P,f q)) :
    ∃ Q⊆P, L<I*(∏ q∈Q,f q) ∧ I*(∏ q∈Q,f q)<T := by
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨∅,by rfl,cross,by simpa using seed⟩
  | @insert q P hn ih =>
    by_cases prev : L<I*(∏x∈P,f x)
    · obtain ⟨Q,sub,lo,hi⟩ := ih (fun x hx => pos x (mem_insert_of_mem hx))
        (fun x hx => step x (mem_insert_of_mem hx)) prev
      exact ⟨Q,sub.trans (subset_insert _ _),lo,hi⟩
    · refine ⟨insert q P,by rfl,cross,?_⟩
      rw [prod_insert hn,mul_left_comm I,mul_comm (f q)]
      exact (mul_le_mul_of_nonneg_right (le_of_not_gt prev) (pos q (mem_insert_self ..))).trans_lt
        (step q (mem_insert_self ..))

private theorem inverse_factor_le_square (q : ℕ) : 1+(q:ℚ)⁻¹ ≤ componentAbundancy q 2 := by
  simp [componentAbundancy,sum_range_succ]

/-- Starting from an arbitrary positive deficient rational index, choose
distinct prime squares in the reduced residue class -1 above any cutoff
so that the resulting index lies strictly inside the stated interval. -/
theorem tune_prime_square_index {m : ℕ} [NeZero m] {I ε : ℚ} (hI : 0<I) (hdef : I<5/3)
    (he : 0<ε) (B : ℕ)
    (growth : ∀ C : ℕ, ∀ R : ℝ, ∃ P : Finset ℕ,
      (∀ q∈P,q.Prime ∧ (q:ZMod m)= -1 ∧ C<q) ∧ R<∏q∈P,(1+(q:ℝ)⁻¹)) :
    ∃ Q : Finset ℕ, (∀ q∈Q,q.Prime ∧ (q:ZMod m)= -1 ∧ B<q) ∧
      5/3-ε<I*(∏q∈Q,componentAbundancy q 2) ∧ I*(∏q∈Q,componentAbundancy q 2)<5/3 := by
  by_cases inside : 5/3-ε<I
  · exact ⟨∅,by simp,by simpa using inside,by simpa using hdef⟩
  have lowpos : 0<5/3-ε := hI.trans_le (le_of_not_gt inside)
  obtain ⟨K,near⟩ := exists_nat_gt ((5/3:ℚ)/ε)
  obtain ⟨P,props,far⟩ := growth (max B K) (((5/3:ℚ)/I:ℚ):ℝ)
  have lift_prod : ((∏q∈P,(1+(q:ℚ)⁻¹) : ℚ):ℝ) = ∏q∈P,(1+(q:ℝ)⁻¹) := by
    push_cast
    rfl
  rw [←lift_prod] at far
  have farQ : (5/3:ℚ)/I < ∏q∈P,(1+(q:ℚ)⁻¹) := by exact_mod_cast far
  have higher : (5/3:ℚ)/I < ∏q∈P,componentAbundancy q 2 := farQ.trans_le
    (prod_le_prod₀ (fun q _ => by positivity) (fun q _ => inverse_factor_le_square q))
  have crosses : 5/3-ε<I*(∏q∈P,componentAbundancy q 2) := by
    have top := (div_lt_iff₀ hI).mp higher
    linarith only [top,he]
  have step (q : ℕ) (hq : q∈P) : (5/3-ε)*componentAbundancy q 2<5/3 := by
    have prime := (props q hq).1
    have cut : K<q := (le_max_right B K).trans_lt (props q hq).2.2
    have close := (div_lt_iff₀ he).mp (near.trans (by exact_mod_cast cut : (K:ℚ)<q))
    have den : 0<(q:ℚ)-1 := sub_pos.mpr (by exact_mod_cast prime.one_lt)
    apply (mul_le_mul_of_nonneg_left (componentAbundancy_lt_limit prime.one_lt 2).le lowpos.le).trans_lt
    rw [←mul_div_assoc,div_lt_iff₀ den]
    linarith only [close]
  obtain ⟨Q,sub,lo,hi⟩ := select_crossing hdef P (fun q => componentAbundancy q 2)
    (fun q _ => zero_le_one.trans (one_le_componentAbundancy q 2)) step crosses
  refine ⟨Q,?_,lo,hi⟩
  intro q hq
  obtain ⟨hp,res,cut⟩ := props q (sub hq)
  exact ⟨hp,res,(le_max_left B K).trans_lt cut⟩

end OddPerfect.FiveThirds
