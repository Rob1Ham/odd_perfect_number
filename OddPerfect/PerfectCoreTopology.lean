module

public import OddPerfect.PerfectSquareResidueTransfer
public import OddPerfect.PerfectLengthRemainder
public import OddPerfect.PerfectNeutralQuartic
public import OddPerfect.PerfectCoreIsolation
public import Mathlib.Topology.GDelta.Basic
import all OddPerfect.PerfectLengthRemainder
import all OddPerfect.Question
import all OddPerfect.PerfectSquareLocalModulus
import Mathlib.Algebra.Order.Ring.Abs

/-!
# The topology of odd canonical cores

BRANCH_MAP: ROOT. Closure argument: characterize the actual existence locus
as a closed set and exhibit an impossible canonical core in each nonempty
finite residue neighborhood. The neighborhoods use both C and σ(C).
-/

public section
namespace OddPerfect.CoreTopology
open ArithmeticFunction Set SquareTail

/-- The complete components of exponent different from two. -/
structure Core where
  val : ℕ
  nontrivial : 1 < val
  odd : Odd val
  canonical : ∀ p ∈ val.primeFactors, val.factorization p ≠ 2

/-- Two cores in the same residue class for both the value and its divisor sum. -/
def Agrees (m : ℕ) (c d : Core) : Prop :=
  c.val ≡ d.val [MOD m] ∧ sigma 1 c.val ≡ sigma 1 d.val [MOD m]

instance : TopologicalSpace Core where
  IsOpen S := ∀ c ∈ S, ∃ m : ℕ, 0 < m ∧ ∀ d, Agrees m c d → d ∈ S
  isOpen_univ := fun _ _ => ⟨1, by decide, fun _ _ => trivial⟩
  isOpen_inter s t hs ht c hc := by
    obtain ⟨m, hm, sm⟩ := hs c hc.1
    obtain ⟨n, hn, tn⟩ := ht c hc.2
    refine ⟨m*n, Nat.mul_pos hm hn, fun d h => ⟨?_, ?_⟩⟩
    · exact sm d ⟨h.1.of_dvd (dvd_mul_right m n), h.2.of_dvd (dvd_mul_right m n)⟩
    · exact tn d ⟨h.1.of_dvd (dvd_mul_left n m), h.2.of_dvd (dvd_mul_left n m)⟩
  isOpen_sUnion S allOpen c hc := by
    obtain ⟨s, hs, cs⟩ := Set.mem_sUnion.mp hc
    obtain ⟨m, hm, inside⟩ := allOpen s hs c cs
    exact ⟨m, hm, fun d h => Set.mem_sUnion.mpr ⟨s, hs, inside d h⟩⟩

/-- At a saturated rank cap the value residue alone identifies the core. -/
theorem val_eq_of_bounded_rank_in_class {c d : Core} (eq : Agrees (c.val^2) c d)
    (rank : d.val.primeFactors.card ≤ c.val.primeFactors.card) : d.val=c.val :=
  core_eq_of_modEq_sq_of_primeFactors_card_le c.nontrivial (Nat.zero_lt_of_lt d.nontrivial) eq.1.symm rank

/-- An odd perfect number is obtained by adding coprime full prime squares. -/
def completable : Set Core :=
  {c | ∃ u : ℕ, LocalSquareTail c.val u ∧ Odd (c.val*u) ∧ (c.val*u).Perfect}

theorem completable_nonempty_iff : completable.Nonempty ↔ OddPerfect.existsOddPerfect := by
  constructor
  · rintro ⟨c,u,_,odd,perf⟩
    exact ⟨c.val*u,odd,perf⟩
  · intro hp
    obtain ⟨c,hc,ho,can,locals⟩ := existsOddPerfect_iff_fixed_core_all_moduli.mp hp
    exact ⟨⟨c,hc,ho,can⟩,(all_moduli_iff_odd_perfect_square_completion hc).mp locals⟩

/-- Every impossible core has an entire congruence neighborhood of impossible cores. -/
theorem isClosed_completable : IsClosed completable := by
  apply isOpen_compl_iff.mp
  intro c hc
  have absent : ¬ ∀ m : ℕ, 0<m → HasOddLocalSquareTail m c.val := by
    intro h
    exact hc ((all_moduli_iff_odd_perfect_square_completion c.nontrivial).mp h)
  push Not at absent
  obtain ⟨m,hm,no⟩ := absent
  refine ⟨m,hm,?_⟩
  intro d eq hd
  obtain ⟨u,tail,odd,perf⟩ := hd
  exact no_odd_perfect_square_tail_of_rejecting_pair hm c.odd d.odd eq.1 eq.2 no u tail odd perf

private def appendQuartic (c : Core) {p : ℕ} (pp : p.Prime) (large : c.val<p) : Core where
  val := c.val*p^4
  nontrivial := c.nontrivial.trans_le (Nat.le_mul_of_pos_right _ (pow_pos pp.pos _))
  odd := c.odd.mul (pp.odd_of_ne_two (by have := c.nontrivial; omega)).pow
  canonical := by
    intro q hq
    have cp := Nat.zero_lt_of_lt c.nontrivial
    rw [Nat.factorization_mul cp.ne' (pow_ne_zero 4 pp.ne_zero),Finsupp.add_apply]
    by_cases eq : q=p
    · subst q
      rw [Nat.factorization_pow_self pp]
      omega
    · have qp := Nat.prime_of_mem_primeFactors hq
      have nd : ¬ q∣p^4 := fun dv => eq ((Nat.prime_dvd_prime_iff_eq qp pp).mp (qp.dvd_of_dvd_pow dv))
      rw [Nat.factorization_eq_zero_of_not_dvd nd,add_zero]
      by_cases mem : q ∈ c.val.primeFactors
      · exact c.canonical q mem
      · have z := Finsupp.notMem_support_iff.mp (show q∉c.val.factorization.support from mem)
        omega

/-- The higher-power tail family contains every square tail. -/
private theorem pure_of_square {C u : ℕ} (hu : LocalSquareTail C u) :
    LengthRemainder.PureThreeLengths u := by
  intro p hp
  exact ⟨1, by rw [hu.2.2 p hp]; decide⟩

/-- Allow any coprime tail with all prime exponents of the form 3^a−1. -/
def lengthCompletable : Set Core :=
  {c | ∃ u : ℕ, 0<u ∧ c.val.Coprime u ∧ LengthRemainder.PureThreeLengths u ∧
    Odd (c.val*u) ∧ (c.val*u).Perfect}

theorem completable_subset_lengthCompletable : completable ⊆ lengthCompletable := by
  rintro c ⟨u,h,o,p⟩
  exact ⟨u,h.1,h.2.1,pure_of_square h,o,p⟩

private theorem class_isOpen (m : ℕ) (hm : 0<m) (c : Core) :
    IsOpen {d | Agrees m c d} := by
  intro d hd
  exact ⟨m,hm,fun f h => ⟨hd.1.trans h.1, hd.2.trans h.2⟩⟩

/-- Each prescribed neighborhood has a larger canonical core outside the
closure of all cores completable even with unrestricted pure-three lengths. -/
theorem exists_impossible_in_class (c : Core) {m : ℕ} (hm : 0<m) (B : ℕ) :
    ∃ d : Core, B<d.val ∧ Agrees m c d ∧ d ∉ closure lengthCompletable := by
  obtain ⟨p,r,pp,large,pr,_,_,_,core,sum,reject⟩ :=
    NeutralQuartic.exists_neutral_quartic_rejecting (Nat.zero_lt_of_lt c.nontrivial) hm B
  have bigger := (le_max_right B c.val).trans_lt ((le_max_right _ _).trans_lt large)
  let d := appendQuartic c pp bigger
  refine ⟨d,?_,⟨core.symm,sum.symm⟩,?_⟩
  · have bp := (le_max_left B c.val).trans_lt ((le_max_right _ _).trans_lt large)
    have p4 : p ≤ p^4 := by simpa using (Nat.pow_le_pow_right pp.pos (by decide : 1≤4))
    exact (bp.trans_le p4).trans_le (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt c.nontrivial))
  · intro inClosure
    obtain ⟨e,same,u,up,co,sh,_,perf⟩ := mem_closure_iff.mp inClosure
      {e | Agrees (r^2) d e} (class_isOpen _ (pow_pos pr.pos _) d) ⟨Nat.ModEq.rfl,Nat.ModEq.rfl⟩
    apply reject e.val (Nat.zero_lt_of_lt e.nontrivial) same.1.symm same.2.symm u up co sh
    rw [sigma_one_apply,(Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf]

theorem lengthCompletable_nowhereDense : IsNowhereDense lengthCompletable := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨m,hm,inside⟩ := (show IsOpen (interior (closure lengthCompletable)) from isOpen_interior) c hc
  obtain ⟨d,_,h,out⟩ := exists_impossible_in_class c hm 0
  exact out (interior_subset (inside d h))

/-- The actual existence locus is closed and nowhere dense for tests
at both the value of the core and its divisor sum. -/
theorem completable_closed_nowhereDense : IsClosed completable ∧ IsNowhereDense completable :=
  ⟨isClosed_completable, lengthCompletable_nowhereDense.mono completable_subset_lengthCompletable⟩

end OddPerfect.CoreTopology

#print axioms OddPerfect.CoreTopology.completable_nonempty_iff
#print axioms OddPerfect.CoreTopology.completable_closed_nowhereDense
