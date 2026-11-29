module

public import OddPerfect.FiveThirdsLengthsThrough185
public import OddPerfect.FiveThirdsLength191Grid
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import all OddPerfect.FiveThirdsLength53Intervals
import all OddPerfect.FiveThirdsFiftyTwo
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality

/-!
# Exclusion of length 191 in the eleven-prime family

BRANCH_MAP: A1. Every multiple of 191 in the length at 61 forces two prime
divisors of its geometric sum. Together with 61 and a prime above 10^32,
these leave room for at most four other prime factors in the cofactor.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- The larger of the two geometric-sum factors used at length 191. -/
abbrev length191Factor : ℕ := 119843358506928431

theorem length_191_output_prime : Nat.Prime length191Factor := by
  primality (cert := .witnesses [
    .lucas {root := 7, primeFactors := [2,5,11,191,5704110352543]},
    .lucas {root := 3, primeFactors := [2,3,7,109,197,903541]}])
    [(by norm_num : Nat.Prime 903541)]

/-- A prime output of an initial geometric sum divides the cofactor at every
multiple of the associated component length, provided it is coprime to 65. -/
theorem sixty_one_output_mem_of_length {v e q : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (len : e+1 ∣ v.factorization 61+1) (prime : q.Prime) (cop : q.Coprime 65)
    (div : q ∣ ∑ i ∈ range (e+1), (61:ℕ)^i) : q ∈ v.primeFactors := by
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv h).2.2.2, hv.ne'⟩
  have hp : Nat.Prime 61 := by decide
  have chain := (IndexComponent.sigma_dvd_of_length_dvd hp len).trans (component_divides hv h61)
  rw [sigma_one_apply_prime_pow hp] at chain
  exact Nat.mem_primeFactors.mpr
    ⟨prime, cop.dvd_of_dvd_mul_left (h ▸ dvd_mul_of_dvd_right (div.trans chain) 61), hv.ne'⟩

/-- Both primes divide the cofactor whenever the component length is a
multiple of 191, without any bound on the number of prime divisors. -/
theorem length_191_forces_two_primes {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (len : 191 ∣ v.factorization 61+1) : 6113 ∈ v.primeFactors ∧ length191Factor ∈ v.primeFactors :=
  ⟨sixty_one_output_mem_of_length (e := 190) hv h len (by norm_num) (by decide) (by decide +kernel),
   sixty_one_output_mem_of_length (e := 190) hv h len length_191_output_prime (by decide) (by decide +kernel)⟩

local notation "I" => componentAbundancy
local notation "H" => primeAbundancyLimit

set_option maxHeartbeats 1000000 in
/-- Remove 61, two ordered fixed primes, and a supplier above 10^32.
The exact abundancies of the middle two components remain available to
a caller that needs to divide their exponent ranges into intervals. -/
theorem cofactor_four_fixed_components {v a b s m : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (small : v.primeFactors.card ≤ 8)
    (ha : a ∈ v.primeFactors) (hb : b ∈ v.primeFactors) (mem : s ∈ v.primeFactors)
    (orderA : 61 < a) (orderB : a < b) (cut : b < 10^32) (large : 10^32 < s)
    (height : m ≤ v.factorization 61) :
    ∃ xs : List ℕ, xs.Pairwise (· < ·) ∧ xs.length ≤ 4 ∧
      (∀ p ∈ xs, p.Prime ∧ p%6=5 ∧ 4≤v.factorization p ∧
        (v.factorization p%6=0 ∨ v.factorization p%6=4)) ∧
      (∀ p ∈ xs, p ≠ a ∧ p ≠ b) ∧
      I 61 m * I a (v.factorization a) * I b (v.factorization b) *
        (xs.map (fun p => I p (v.factorization p))).prod ≤ (65/61:ℚ) ∧
      (65/61:ℚ) ≤ H 61 * I a (v.factorization a) * I b (v.factorization b) * H (10^32) *
        (xs.map (fun p => I p (v.factorization p))).prod := by
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv h).2.2.2, hv.ne'⟩
  let S : Finset ℕ := {61,a,b,s}
  let R := v.primeFactors \ S
  let f := fun p => I p (v.factorization p)
  have fixed : S ⊆ v.primeFactors := by
    intro p hp
    simp only [S,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have nf : b ∉ ({s} : Finset ℕ) := by simpa using (cut.trans large).ne
  have na : a ∉ ({b,s} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨orderB.ne,(orderB.trans (cut.trans large)).ne⟩
  have n61 : 61 ∉ ({a,b,s} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨orderA.ne,(orderA.trans orderB).ne,(orderA.trans (orderB.trans (cut.trans large))).ne⟩
  have card : S.card = 4 := by simp only [S,card_insert_of_notMem n61,card_insert_of_notMem na,
    card_insert_of_notMem nf,card_singleton]
  have prodS : S.prod f = f 61 * f a * f b * f s := by
    simp only [S,prod_insert n61,prod_insert na,prod_insert nf,prod_singleton,mul_assoc]
  have one (p : ℕ) : 1 ≤ f p := one_le_componentAbundancy _ _
  have nonneg (p : ℕ) := zero_le_one.trans (one p)
  have perm : ((R.sort).map f).prod = R.prod f :=
    ((R.sort_perm_toList (· ≤ ·)).map f).prod_eq.trans (prod_map_toList R f)
  have eqn : (65/61:ℚ) = S.prod f * ((R.sort).map f).prod := by
    rw [perm,mul_comm,prod_sdiff fixed]
    exact FortyOneThreeLarge.exact_product hv h
  have lower : I 61 m * f a * f b ≤ S.prod f := by
    rw [prodS]
    have at61 := (componentAbundancy_strictMono (b := 61) (by decide)).monotone height
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right at61 (nonneg a)) (nonneg b)).trans
      (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (nonneg 61) (nonneg a)) (nonneg b)) (one s))
  have ceil {p : ℕ} (hp : p ∈ v.primeFactors) : f p ≤ H p := by
    have gt := (Nat.prime_of_mem_primeFactors hp).one_lt
    simpa only [f,primeAbundancyLimit,Nat.cast_sub gt.le,Nat.cast_one] using (componentAbundancy_lt_limit gt _).le
  have upper : S.prod f ≤ H 61 * f a * f b * H (10^32) := by
    rw [prodS]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ceil h61) (nonneg a)) (nonneg b))
      ((ceil mem).trans (primeAbundancyLimit_antitone (by decide) large.le)) (nonneg s)
      (mul_nonneg (mul_nonneg ((nonneg 61).trans (ceil h61)) (nonneg a)) (nonneg b))
  have rest : 0 ≤ ((R.sort).map f).prod := perm ▸ zero_le_one.trans (one_le_prod₀ (fun p _ => one p))
  have good {p} (hp : p ∈ R.sort) : p ∈ v.primeFactors ∧ p ∉ S :=
    mem_sdiff.mp ((R.mem_sort (· ≤ ·)).mp hp)
  refine ⟨R.sort, (sortedLT_sort R).pairwise, ?_, ?_, ?_, ?_, ?_⟩
  · rw [length_sort,show R.card = v.primeFactors.card-S.card from card_sdiff_of_subset fixed,card]
    omega
  · intro p hp
    obtain ⟨pm,free⟩ := good hp
    have away : p ≠ 61 := fun eq => free (by simp [S,eq])
    obtain ⟨res,_,floor⟩ := FortyOneThreeLarge.basic_residues hv h hs pm away
    exact ⟨Nat.prime_of_mem_primeFactors pm,res,floor,cofactor_exponents_mod_six hv h hs pm⟩

  · intro p hp
    exact ⟨fun eq => (good hp).2 (by simp [S,eq]),fun eq => (good hp).2 (by simp [S,eq])⟩
  · have lo := (mul_le_mul_of_nonneg_right lower rest).trans eqn.ge
    dsimp only [f] at lo
    exact lo
  · have hi := eqn.le.trans (mul_le_mul_of_nonneg_right upper rest)
    dsimp only [f] at hi
    exact hi

/-- With an actual cofactor prime above 10^32, at most eight primes in the
cofactor exclude every multiple of 191 in the length at 61. -/
theorem cofactor_length_191_excluded {v s : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (small : v.primeFactors.card ≤ 8)
    (mem : s ∈ v.primeFactors) (large : 10^32 < s) : ¬191 ∣ v.factorization 61+1 := by
  intro len
  obtain ⟨ha,hb⟩ := length_191_forces_two_primes hv h len
  have height : 190 ≤ v.factorization 61 := by
    have := Nat.le_of_dvd (Nat.succ_pos _) len
    omega
  obtain ⟨xs,sorted,room,good,_,lower,upper⟩ := cofactor_four_fixed_components hv h hs small
    ha hb mem (by decide) (by decide) (by decide) large height
  let f := fun p => I p (v.factorization p)
  have nn (p : ℕ) : 0 ≤ f p := zero_le_one.trans (one_le_componentAbundancy _ _)
  have rest : 0 ≤ (xs.map f).prod := zero_le_one.trans (Length53Intervals.prod_one_le (v.factorization ·) xs)
  apply Length191Grid.exclude (v.factorization ·) sorted good room
  · have heightA := FortyOneThreeLarge.four_le hv h hs ha
    have mono := (componentAbundancy_strictMono (b := 6113) (by decide)).monotone heightA
    have oneB := one_le_componentAbundancy length191Factor (v.factorization length191Factor)
    have start : 0 ≤ I 61 190 := zero_le_one.trans (one_le_componentAbundancy _ _)
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left mono start).trans
      (le_mul_of_one_le_right (mul_nonneg start (nn 6113)) oneB)) rest).trans lower
  · have ceil {p : ℕ} (hp : p ∈ v.primeFactors) : f p ≤ H p := by
      have gt := (Nat.prime_of_mem_primeFactors hp).one_lt
      simpa only [f,primeAbundancyLimit,Nat.cast_sub gt.le,Nat.cast_one] using (componentAbundancy_lt_limit gt _).le
    have pos61 : 0 ≤ H 61 := by norm_num [primeAbundancyLimit]
    have up := mul_le_mul (mul_le_mul_of_nonneg_left (ceil ha) pos61) (ceil hb) (nn _)
      (mul_nonneg pos61 ((nn _).trans (ceil ha)))
    exact upper.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up
      (by decide +kernel : 0 ≤ H (10^32))) rest)

/-- The large supplier in the original witness belongs to its cofactor. -/
theorem five_thirds_large_cofactor_prime {v d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (small : (5*d).primeFactors.card ≤ 11)
    (hv : 0 < v) (decomp : d = 3^2*13^2*v) : ∃ p ∈ v.primeFactors, 10^32 < p := by
  obtain ⟨p,pd,large,_⟩ := five_thirds_large_eighteenth_lift_of_card_le_eleven hd h hc small
  rw [decomp,Nat.primeFactors_mul (by decide) hv.ne',mem_union] at pd
  exact ⟨p,pd.resolve_left (fun fixed => (show 3^2*13^2 < p from
    (by decide : 3^2*13^2 < 10^32).trans large).not_ge
      (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactors fixed))),large⟩

/-- No eleven-prime two-residue 5/3 witness can have its length at 61
divisible by 191. -/
theorem five_thirds_length_191_excluded {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) : ¬191 ∣ d.factorization 61+1 := by
  obtain ⟨v,decomp,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  obtain ⟨p,pv,large⟩ := five_thirds_large_cofactor_prime hd h hc small hv decomp
  have card := cofactor_support_card_add_three hv bal decomp
  rw [same]
  exact cofactor_length_191_excluded hv bal hs (by omega) pv large

theorem five_thirds_sixty_one_ge_196_of_card_le_eleven {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) : 196 ≤ d.factorization 61 := by
  obtain ⟨lower,_,mod⟩ := five_thirds_sixty_one_exponent_range_of_card_le_eleven hd h hc small
  have excluded := five_thirds_length_191_excluded hd h hc small
  omega

end OddPerfect.FiveThirds
