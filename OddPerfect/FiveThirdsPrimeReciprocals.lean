module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ordinary prime reciprocals in a reduced residue class

BRANCH_MAP: ROOT. Closure argument: refute the conjunction of a fixed-modulus
balance test and any fixed index gap as an exclusion in the cap-two shape.

The von Mangoldt series has a positive residue at one. If the ordinary prime
reciprocals converged in this class, dominated convergence would make this
residue zero. The resulting finite products can use only primes above any
prescribed threshold.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter Finset
open scoped Topology

private noncomputable def normalizedTerm {m : ℕ} (a : ZMod m) (t : ℝ) (n : ℕ) : ℝ :=
  t * (residueClass a n / (n:ℝ)^(1+t))

private theorem prime_bound {n : ℕ} (hn : n.Prime) {t : ℝ} (ht : 0<t) :
    t*(Real.log n / (n:ℝ)^(1+t)) ≤ (n:ℝ)⁻¹ := by
  have hnp : (0:ℝ)<n := by exact_mod_cast hn.pos
  have h := (le_div_iff₀ ht).mp (Real.log_le_rpow_div hnp.le ht)
  rw [Real.rpow_add hnp, Real.rpow_one,mul_div_assoc']
  apply (div_le_iff₀ (mul_pos hnp (Real.rpow_pos_of_pos hnp _))).mpr
  rw [←mul_assoc,inv_mul_cancel₀ hnp.ne',one_mul]
  linarith

private theorem normalized_bound {m : ℕ} (a : ZMod m) {t : ℝ} (ht : 0<t) (ht1 : t≤1) (n : ℕ) :
    ‖normalizedTerm a t n‖ ≤
      (if n.Prime then 0 else residueClass a n)/(n:ℝ) +
      (if n.Prime ∧ (n:ZMod m)=a then (n:ℝ)⁻¹ else 0) := by
  have hnon : 0 ≤ normalizedTerm a t n := mul_nonneg ht.le
    (div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [Real.norm_eq_abs,abs_of_nonneg hnon]
  by_cases hp : n.Prime
  · by_cases ha : (n : ZMod m)=a
    · simpa [normalizedTerm,residueClass,hp,ha,vonMangoldt_apply_prime hp]
        using prime_bound hp ht
    · simp [normalizedTerm,residueClass,hp,ha]
  · simp only [hp,ite_false,false_and,add_zero]
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [normalizedTerm]
    have hn0 : (0:ℝ)<n := by exact_mod_cast hn
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    calc
      normalizedTerm a t n ≤ 1*(residueClass a n/(n:ℝ)^(1+t)) :=
        mul_le_mul_of_nonneg_right ht1 (div_nonneg (residueClass_nonneg a _) (Real.rpow_nonneg hn0.le _))
      _ ≤ residueClass a n/n := by
        rw [one_mul]
        apply div_le_div_of_nonneg_left (residueClass_nonneg a n) hn0
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1≤1+t)

private theorem normalized_continuous {m : ℕ} (a : ZMod m) (n : ℕ) :
    Tendsto (fun t : ℝ => normalizedTerm a t n) (𝓝 0) (𝓝 0) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [normalizedTerm]
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have h : ContinuousAt (fun t : ℝ => t * (residueClass a n/(n:ℝ)^(1+t))) 0 := by
    apply continuousAt_id.mul
    apply continuousAt_const.div
    · exact (Real.continuous_const_rpow hn0.ne').continuousAt.comp (continuousAt_const.add continuousAt_id)
    · positivity
  simpa [normalizedTerm] using h.tendsto

/-- The ordinary reciprocals of primes in any invertible residue class have divergent sum. -/
theorem not_summable_prime_reciprocals {m : ℕ} [NeZero m] {a : ZMod m} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n:ZMod m)=a then (n:ℝ)⁻¹ else 0) := by
  intro assumed
  let t (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos (j) : 0<t j := by dsimp [t]; positivity
  have le1 (j) : t j≤1 := by dsimp [t]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg j (α:=ℝ)]
  have dominated := (summable_residueClass_non_primes_div a).add assumed
  have hzero : Tendsto (fun j : ℕ => ∑' n : ℕ,normalizedTerm a (t j) n) atTop (𝓝 0) := by
    simpa only [tsum_zero] using (tendsto_tsum_of_dominated_convergence
      (f:=fun j n => normalizedTerm a (t j) n) (g:=fun _ => (0:ℝ)) dominated
      (fun n => (normalized_continuous a n).comp ht)
      (Eventually.of_forall (fun j n => normalized_bound a (pos j) (le1 j) n)))
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have limit0 : Tendsto (fun j : ℕ => (∑' n : ℕ,normalizedTerm a (t j) n)+t j*C) atTop (𝓝 0) := by
    simpa using hzero.add (ht.mul_const C)
  have positive : (0:ℝ)<(m.totient:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast m.totient.pos_of_neZero)
  apply positive.not_ge
  apply ge_of_tendsto' limit0
  intro j
  have h := hC (x:=1+t j) ⟨by linarith [pos j],by linarith [le1 j]⟩
  rw [add_sub_cancel_left] at h
  have h' := (div_le_iff₀ (pos j)).mp (sub_le_iff_le_add.mp h)
  unfold normalizedTerm
  rw [tsum_mul_left]
  linarith only [h']

private theorem sum_le_product (P : Finset ℕ) :
    1+∑p∈P,(p:ℝ)⁻¹ ≤ ∏p∈P,(1+(p:ℝ)⁻¹) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [sum_insert hp,prod_insert hp]
    have nonneg : 0≤∑ n∈P,(n:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
    calc
      1+((p:ℝ)⁻¹+∑ n∈P,(n:ℝ)⁻¹) ≤ (1+(p:ℝ)⁻¹)*(1+∑ n∈P,(n:ℝ)⁻¹) := by
        nlinarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ)≤p)) nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

/-- A finite product over primes in the reduced class can exceed any prescribed
real threshold even when every prime below a chosen bound is removed. -/
theorem exists_prime_product_gt {m : ℕ} [NeZero m] {a : ZMod m} (ha : IsUnit a) (B : ℕ) (R : ℝ) :
    ∃ P : Finset ℕ, (∀ p∈P, p.Prime ∧ (p:ZMod m)=a ∧ B<p) ∧ R<∏p∈P,(1+(p:ℝ)⁻¹) := by
  let f (p : ℕ) : ℝ := if p.Prime ∧ (p:ZMod m)=a ∧ B<p then (p:ℝ)⁻¹ else 0
  have div : ¬ Summable f := by
    intro hs
    apply not_summable_prime_reciprocals ha
    apply hs.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop B] with p hp
    simp [f,hp]
  obtain ⟨S,hs⟩ : ∃ S : Finset ℕ, R<∑n∈S,f n := by
    by_contra! h
    exact div (summable_of_sum_le (fun n => by dsimp [f]; split <;> positivity) h)
  let P : Finset ℕ := S.filter (fun p : ℕ => p.Prime ∧ (p:ZMod m)=a ∧ B<p)
  have res : R<∑n∈P,(n:ℝ)⁻¹ := by simpa [P,f,sum_filter] using hs
  refine ⟨P,fun p hp => (mem_filter.mp hp).2,?_⟩
  linarith [sum_le_product P]

end OddPerfect.FiveThirds
