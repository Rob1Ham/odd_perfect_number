module

public import OddPerfect.FiveThirdsThreePrimeOutputsData
public import OddPerfect.FiveThirdsLength191
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import all OddPerfect.FiveThirdsFourSlotGrid
import Mathlib.Tactic.Primality.Lucas

/-!
# Fifteen exclusions from three forced geometric-sum factors

BRANCH_MAP: A1. Any multiple of a listed index forces all three associated
primes into the cofactor. Together with 61 and the large supplier this leaves
at most three other prime components, whose full index intervals miss 65/61.
-/

public section
namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset FourSlotGrid FourSlotSearch ThreePrimeOutputs
open Mathlib.Tactic.Primality

/-- The fifteen indices whose three forced factors close the small-support branch. -/
@[expose] def threeOutputLengths : List ℕ := ThreePrimeOutputs.rows.map ThreePrimeOutputs.Row.length

/-- The three listed prime factors must each divide the cofactor whenever
the row index divides the actual length at 61, independently of support size. -/
theorem three_output_primes_forced {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    {r : ThreePrimeOutputs.Row} (hr : r ∈ ThreePrimeOutputs.rows)
    (len : r.length ∣ v.factorization 61+1) {q : ℕ} (hq : q ∈ r.outputs) :
    q ∈ v.primeFactors := by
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

private theorem lower_mul {m n : ℕ} {x y : ℚ} (hx : val m ≤ x) (hy : val n ≤ y) :
    val (times m n) ≤ x*y :=
  (times_le _ _).trans (mul_le_mul hx hy (val_nonneg _) ((val_nonneg _).trans hx))

private theorem upper_mul {m n : ℕ} {x y : ℚ} (hx : x ≤ val m) (hy : y ≤ val n) (ny : 0 ≤ y) :
    x*y ≤ val (hiTimes m n) :=
  (mul_le_mul hx hy ny (val_nonneg _)).trans (le_hiTimes _ _)

set_option maxHeartbeats 2000000 in
/-- The fifteen rows exclude every multiple in the eight-prime cofactor
family once a prime larger than 10^32 is available. -/
theorem cofactor_three_output_length_excluded {v s : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (small : v.primeFactors.card ≤ 8)
    (mem : s ∈ v.primeFactors) (large : 10^32 < s)
    {r : ThreePrimeOutputs.Row} (hr : r ∈ ThreePrimeOutputs.rows) : ¬r.length ∣ v.factorization 61+1 := by
  intro len
  obtain ⟨lengthLo,first,ab,bc,cut⟩ := row_bounds hr
  have lenLo := Nat.le_of_dvd (Nat.succ_pos _) len
  have height : 190 ≤ v.factorization 61 := by omega
  have ma := three_output_primes_forced hv h hr len (q:=r.a) (by simp [ThreePrimeOutputs.Row.outputs])
  have mb := three_output_primes_forced hv h hr len (q:=r.b) (by simp [ThreePrimeOutputs.Row.outputs])
  have mc := three_output_primes_forced hv h hr len (q:=r.c) (by simp [ThreePrimeOutputs.Row.outputs])
  have m61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩
  let S : Finset ℕ := {61,r.a,r.b,r.c,s}
  let R := v.primeFactors \ S
  let f := fun p => componentAbundancy p (v.factorization p)
  have fixed : S ⊆ v.primeFactors := by
    intro p hp
    simp only [S,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
  have nc : r.c ∉ ({s} : Finset ℕ) := by simpa using (cut.trans large).ne
  have nb : r.b ∉ ({r.c,s} : Finset ℕ) := by simp only [mem_insert,mem_singleton,not_or]; omega
  have na : r.a ∉ ({r.b,r.c,s} : Finset ℕ) := by simp only [mem_insert,mem_singleton,not_or]; omega
  have n61 : 61 ∉ ({r.a,r.b,r.c,s} : Finset ℕ) := by simp only [mem_insert,mem_singleton,not_or]; omega
  have card : S.card=5 := by simp only [S,card_insert_of_notMem n61,card_insert_of_notMem na,
    card_insert_of_notMem nb,card_insert_of_notMem nc,card_singleton]
  have prodS : S.prod f = f 61 * f r.a * f r.b * f r.c * f s := by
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
  have hspos := (Nat.prime_of_mem_primeFactors mem).one_lt
  have highS : f s ≤ val (lim (10^32)) :=
    (by simpa only [f,primeAbundancyLimit,Nat.cast_sub hspos.le,Nat.cast_one] using
      (componentAbundancy_lt_limit hspos _).le : f s ≤ primeAbundancyLimit s).trans
      ((primeAbundancyLimit_antitone (by decide) large.le).trans (limit_le_lim (p:=10^32) (by decide)))
  have lowerFixed : val (ThreePrimeOutputs.lower r) ≤ S.prod f := by
    rw [prodS]
    have base := lower_mul (lower_mul (lower_mul l61 (low ma)) (low mb)) (low mc)
    exact base.trans (le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (mul_nonneg (nn 61) (nn r.a)) (nn r.b)) (nn r.c)) (one s))
  have upperFixed : S.prod f ≤ val (ThreePrimeOutputs.upper r) := by
    rw [prodS]
    exact upper_mul (upper_mul (upper_mul (upper_mul (high m61) (high ma) (nn _))
      (high mb) (nn _)) (high mc) (nn _)) highS (nn _)
  have rest : 0 ≤ (R.sort.map f).prod := perm ▸ zero_le_one.trans (one_le_prod₀ (fun p _ => one p))
  exact iCheck_sound (v.factorization ·) (sortedLT_sort R).pairwise
    (fun p hp => by have := (good hp).2.1; omega) (fun _ hp => good hp) rfl (grid hr room)
    ((mul_le_mul_of_nonneg_right lowerFixed rest).trans exactProd.ge)
    (exactProd.le.trans (mul_le_mul_of_nonneg_right upperFixed rest))

/-- Every listed index is excluded as a divisor of the actual exponent
length at 61 in the eleven-prime, two-residue 5/3 witness family. -/
theorem five_thirds_three_output_length_excluded {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) {k : ℕ} (hk : k ∈ threeOutputLengths) :
    ¬k ∣ d.factorization 61+1 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  obtain ⟨v,decomp,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  obtain ⟨p,pv,large⟩ := five_thirds_large_cofactor_prime hd h hc small hv decomp
  have card := cofactor_support_card_add_three hv bal decomp
  rw [same]
  exact cofactor_three_output_length_excluded hv bal hs (by omega) pv large hr

end OddPerfect.FiveThirds
