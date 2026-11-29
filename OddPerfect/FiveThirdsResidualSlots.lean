module

public import OddPerfect.FiveThirdsResidualSlotsData
public import OddPerfect.FiveThirdsThreePrimeOutputs
import all OddPerfect.FiveThirdsThreePrimeOutputs
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import all OddPerfect.FiveThirdsFourSlotGrid
import Mathlib.Tactic.Primality.Lucas

/-!
# Two named outputs, a residual output, and the large supplier

BRANCH_MAP: A1. With 61 and four other known distinct cofactor primes
there is room for at most three further components. The actual exponent
at the residual prime is unbounded; its limiting index at the certified
floor suffices for all twenty-two rows.
-/

public section
namespace OddPerfect.FiveThirds.ResidualSlots
open ArithmeticFunction Finset FourSlotGrid FourSlotSearch
open Mathlib.Tactic.Primality

/-- Every multiple of the index forces both named outputs into the cofactor,
independently of the number of primes dividing it. -/
theorem named_output_mem {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    {r : Row} (hr : r ∈ regularRows) (len : r.length ∣ v.factorization 61+1)
    {q : ℕ} (hq : q ∈ [r.a,r.b]) : q ∈ v.primeFactors := by
  obtain ⟨prime,big,cop,power⟩ := row_output hr hq
  have pos := (row_bounds hr).1
  have restore : r.length-1+1=r.length := by omega
  apply sixty_one_output_mem_of_length (e:=r.length-1) hv h (restore.symm ▸ len) prime cop
  rw [restore]
  have reduce : 61^r.length ≡ 1 [MOD q] := by
    change 61^r.length % q = 1 % q
    rw [← powMod_def,power,Nat.mod_eq_of_lt (by omega : 1 < q)]
  have div := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 61))).mp reduce.symm
  rw [← geom_sum_mul_of_one_le (by decide : 1 ≤ 61)] at div
  exact (prime.dvd_mul.mp div).resolve_right (fun d =>
    (Nat.le_of_dvd (by decide : 0 < 61-1) d).not_gt (by omega))

set_option maxHeartbeats 2000000 in
/-- The stated cofactor memberships and bounds suffice to close the interval.
Only the anonymous prime and the supplier require a separate distinctness hypothesis. -/
theorem cofactor_excluded {v s q : ℕ} {r : Row} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (small : v.primeFactors.card ≤ 8)
    (hr : r ∈ regularRows) (height : 190 ≤ v.factorization 61)
    (ma : r.a ∈ v.primeFactors) (mb : r.b ∈ v.primeFactors)
    (ms : s ∈ v.primeFactors) (large : 10^32 < s)
    (mq : q ∈ v.primeFactors) (above : r.cutoff < q) (distinct : q ≠ s) : False := by
  obtain ⟨_,first,ab,bc,cut⟩ := row_bounds hr
  have m61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩
  let S : Finset ℕ := {61,r.a,r.b,q,s}
  let R := v.primeFactors \ S
  let f := fun p => componentAbundancy p (v.factorization p)
  have fixed : S ⊆ v.primeFactors := by
    intro p hp
    simp only [S,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
  have nc : q ∉ ({s} : Finset ℕ) := by simpa using distinct
  have nb : r.b ∉ ({q,s} : Finset ℕ) := by simp only [mem_insert,mem_singleton,not_or]; omega
  have na : r.a ∉ ({r.b,q,s} : Finset ℕ) := by simp only [mem_insert,mem_singleton,not_or]; omega
  have n61 : 61 ∉ ({r.a,r.b,q,s} : Finset ℕ) := by simp only [mem_insert,mem_singleton,not_or]; omega
  have card : S.card=5 := by simp only [S,card_insert_of_notMem n61,card_insert_of_notMem na,
    card_insert_of_notMem nb,card_insert_of_notMem nc,card_singleton]
  have prodS : S.prod f = f 61 * f r.a * f r.b * f q * f s := by
    simp only [S,prod_insert n61,prod_insert na,prod_insert nb,prod_insert nc,prod_singleton,mul_assoc]
  have one (p : ℕ) : 1 ≤ f p := one_le_componentAbundancy _ _
  have nn (p : ℕ) := zero_le_one.trans (one p)
  have perm : ((R.sort).map f).prod = R.prod f :=
    ((R.sort_perm_toList (· ≤ ·)).map f).prod_eq.trans (prod_map_toList R f)
  have exactProd : (65/61:ℚ) = S.prod f * ((R.sort).map f).prod := by
    rw [perm,mul_comm,prod_sdiff fixed]
    exact FortyOneThreeLarge.exact_product hv h
  have room : R.sort.length ≤ 3 := by
    rw [length_sort,show R.card=v.primeFactors.card-S.card from card_sdiff_of_subset fixed,card]
    omega
  have good {p} (hp : p ∈ R.sort) : p.Prime ∧ p%6=5 ∧ 4≤v.factorization p ∧
      (v.factorization p%6=0 ∨ v.factorization p%6=4) := by
    obtain ⟨pm,free⟩ := mem_sdiff.mp ((R.mem_sort (· ≤ ·)).mp hp)
    have away : p ≠ 61 := fun eq => free (by simp [S,eq])
    obtain ⟨res,_,floor⟩ := FortyOneThreeLarge.basic_residues hv h hs pm away
    exact ⟨Nat.prime_of_mem_primeFactors pm,res,floor,cofactor_exponents_mod_six hv h hs pm⟩
  have low {p} (pm : p ∈ v.primeFactors) : val (lowH p 4) ≤ f p :=
    (lowH_le (Nat.prime_of_mem_primeFactors pm).one_lt _).trans
      ((componentAbundancy_strictMono (Nat.prime_of_mem_primeFactors pm).pos).monotone
        (FortyOneThreeLarge.four_le hv h hs pm))
  have high {p} (pm : p ∈ v.primeFactors) : f p ≤ val (lim p) :=
    le_lim (Nat.prime_of_mem_primeFactors pm).one_lt _
  have l61 : val (lowH 61 190) ≤ f 61 := (lowH_le (p:=61) (by decide) 190).trans
    ((componentAbundancy_strictMono (b:=61) (by decide)).monotone height)
  have cap {p bound : ℕ} (pm : p ∈ v.primeFactors) (boundGt : 1 < bound) (gt : bound < p) :
      f p ≤ val (lim bound) := by
    have pgt := (Nat.prime_of_mem_primeFactors pm).one_lt
    have step : f p ≤ primeAbundancyLimit p := by
      simpa only [f,primeAbundancyLimit,Nat.cast_sub pgt.le,Nat.cast_one] using
        (componentAbundancy_lt_limit pgt _).le
    exact step.trans ((primeAbundancyLimit_antitone boundGt gt.le).trans (limit_le_lim boundGt))
  have lowerFixed : val (lower r) ≤ S.prod f := by
    rw [prodS]
    have base := lower_mul (lower_mul l61 (low ma)) (low mb)
    have nnBase := mul_nonneg (mul_nonneg (nn 61) (nn r.a)) (nn r.b)
    exact base.trans ((le_mul_of_one_le_right nnBase (one q)).trans
      (le_mul_of_one_le_right (mul_nonneg nnBase (nn q)) (one s)))
  have upperFixed : S.prod f ≤ val (upper r) := by
    rw [prodS]
    exact upper_mul (upper_mul (upper_mul (upper_mul (high m61) (high ma) (nn _))
      (high mb) (nn _)) (cap mq (by omega) above) (nn _)) (cap ms (by decide) large) (nn _)
  have rest : 0 ≤ (R.sort.map f).prod := perm ▸ zero_le_one.trans (one_le_prod₀ (fun p _ => one p))
  exact iCheck_sound (v.factorization ·) (sortedLT_sort R).pairwise
    (fun p hp => by have := (good hp).2.1; omega) (fun _ hp => good hp) rfl (grid hr room)
    ((mul_le_mul_of_nonneg_right lowerFixed rest).trans exactProd.ge)
    (exactProd.le.trans (mul_le_mul_of_nonneg_right upperFixed rest))

/-- At every multiple of a row index, the presence of the two further
distinct prime bases contradicts the actual cofactor balance. -/
theorem cofactor_not_dvd {v s q : ℕ} {r : Row} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (small : v.primeFactors.card ≤ 8)
    (hr : r ∈ regularRows) (ms : s ∈ v.primeFactors) (large : 10^32 < s)
    (mq : q ∈ v.primeFactors) (above : r.cutoff < q) (distinct : q ≠ s) :
    ¬r.length ∣ v.factorization 61+1 := by
  intro len
  have height := Nat.le_of_dvd (Nat.succ_pos _) len
  have lower := (row_bounds hr).1
  exact cofactor_excluded hv h hs small hr (by omega)
    (named_output_mem hv h hr len (q:=r.a) (by simp)) (named_output_mem hv h hr len (q:=r.b) (by simp))
    ms large mq above distinct

/-- The 8273 row needs only the one-hundred-million residual-prime floor. -/
theorem cofactor_not_dvd_8273 {v s q : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (small : v.primeFactors.card ≤ 8)
    (ms : s ∈ v.primeFactors) (large : 10^32 < s)
    (mq : q ∈ v.primeFactors) (above : 10^8 < q) (distinct : q ≠ s) :
    ¬8273 ∣ v.factorization 61+1 :=
  cofactor_not_dvd (r:=⟨8273,16547,711479,10^8⟩) hv h hs small (by simp [regularRows])
    ms large mq above distinct

end OddPerfect.FiveThirds.ResidualSlots
