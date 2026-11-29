module

public import OddPerfect.FiveThirdsFourSlotSupport
public import OddPerfect.FiveThirdsLength107LargeSource
public import OddPerfect.FiveThirdsLength107SmallRoots
public import OddPerfect.FiveThirdsPrefixSize
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import OddPerfect.Order
import OddPerfect.Touchard
import Mathlib.FieldTheory.Finite.Basic

/-!
# The prime forced by a multiple of length 107 cannot receive enough copies

BRANCH_MAP: A1.
Closure: Exclude every multiple of 107 in the length at 61 in the eleven-prime
two-residue family by comparing the required return to the independently proved cofactor bound.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset
private abbrev Q := length107Output

set_option exponentiation.threshold 393216 in
private theorem component_length_bounds {v s : ℕ} (hv : 0 < v) (hs : s ∈ v.primeFactors)
    (ceiling : v < 62^65536) :
    v.factorization s+1 ≤ 393216 ∧ (62 ≤ s → v.factorization s+1 ≤ 65536) := by
  have positive := (Nat.prime_of_mem_primeFactors hs).two_le
  have base := Nat.le_of_dvd hv (Nat.ordProj_dvd v s)
  change s^v.factorization s ≤ v at base
  constructor
  · by_contra! high
    have lower := (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 393216 ≤ v.factorization s)).trans (Nat.pow_le_pow_left positive _)
    have compare : (62:ℕ)^65536 ≤ 2^393216 := by
      rw [show 393216 = 6*65536 by decide, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact (base.trans_lt ceiling).not_ge (compare.trans lower)
  · intro hs62
    by_contra! high
    have lower := (Nat.pow_le_pow_right (by decide : 0<62)
      (by omega : 65536 ≤ v.factorization s)).trans (Nat.pow_le_pow_left hs62 _)
    exact (base.trans_lt ceiling).not_ge lower

private theorem small_source {v s : ℕ} (hv : 0 < v) (hp : s ∈ v.primeFactors)
    (shape : v.factorization s%6=0 ∨ v.factorization s%6=4)
    (ceiling : v < 62^65536) (small : s ≤ 10^17)
    (output : Q ∣ sigma 1 (s^v.factorization s)) : s = 61 := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have qprime := length_one_hundred_seven_output_prime
  let _ : Fact Q.Prime := ⟨qprime⟩
  let m := orderOf (s : ZMod Q)
  have ltq : s < Q := small.trans_lt (by decide)
  have nz : (s : ZMod Q) ≠ 0 := by
    intro eq
    exact ltq.not_ge (Nat.le_of_dvd prime.pos ((ZMod.natCast_eq_zero_iff _ _).mp eq))
  have one : (s : ZMod Q) ≠ 1 := by
    intro eq
    have vals := congrArg ZMod.val eq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ltq, ZMod.val_one'' (by decide : Q≠1)] at vals
    exact prime.one_lt.ne' vals
  have divides : m ∣ v.factorization s+1 := by
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff prime qprime, ite_eq_right one] at output
    exact output
  have pos := Nat.pos_of_dvd_of_pos divides (Nat.succ_pos _)
  have nontriv : 1 < m := by
    have ne : m ≠ 1 := fun eq => one (orderOf_eq_one_iff.mp eq)
    omega
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ v.factorization s+1)
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ v.factorization s+1)
  have cp : m.Coprime 6 := ((h2.mul_left h3).coprime_dvd_right divides).symm
  have le := Nat.le_of_dvd (Nat.succ_pos _) divides
  obtain ⟨bound,joint⟩ := component_length_bounds hv hp ceiling
  have poweq : (s : ZMod Q)^m = 1 := pow_orderOf_eq_one _
  have con := (ZMod.natCast_eq_natCast_iff (s^m) 1 Q).mp (by simpa using poweq)
  have root := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ prime.pos)).mp con.symm
  exact length107_small_return_base_eq_sixty_one prime small nontriv
    (ZMod.orderOf_dvd_card_sub_one nz) cp (le.trans bound) (fun hs => le.trans (joint hs)) root

private theorem single_copy_of_prime_block {q b n e : ℕ} (prime : q.Prime) (odd : Odd q)
    (base : b.Prime) (npositive : 0<n) (block : b^n-1 = q*(b-1))
    (noBase : ¬q ∣ b) (noPred : ¬q ∣ b-1) (len : n ∣ e+1) (short : e+1 < q) :
    (sigma 1 (b^e)).factorization q = 1 := by
  let _ : Fact q.Prime := ⟨prime⟩
  obtain ⟨k,hk⟩ := len
  have kpos : 0<k := Nat.pos_of_ne_zero (fun eq => by simp [eq] at hk)
  have kle : k ≤ e+1 := hk ▸ Nat.le_mul_of_pos_left k npositive
  have klt : k < q := kle.trans_lt short
  have nodiv := Nat.not_dvd_of_pos_of_lt kpos klt
  have block_dvd : q ∣ b^n-1 := by rw [block]; exact dvd_mul_right _ _
  have val := Nat.multiplicity_pow_sub_pow (p := q) (x := b^n) (y := 1)
    odd (one_lt_pow₀ base.one_lt npositive.ne') block_dvd
    (fun dv => noBase (prime.dvd_of_dvd_pow dv)) (n := k) kpos.ne'
  simp only [one_pow, Nat.multiplicity_eq_factorization prime] at val
  have predpos : 0 < b-1 := Nat.sub_pos_of_lt base.one_lt
  have source : (b^n-1).factorization q = 1 := by
    rw [block, Nat.factorization_mul prime.ne_zero predpos.ne', Finsupp.add_apply,
      prime.factorization_self, Nat.factorization_eq_zero_of_not_dvd noPred, add_zero]
  rw [source, Nat.factorization_eq_zero_of_not_dvd nodiv,add_zero] at val
  have geo : sigma 1 (b^e) * (b-1) = (b^n)^k-1 := by
    rw [sigma_one_apply_prime_pow base, ← pow_mul, ← hk]
    exact geom_sum_mul_of_one_le base.one_lt.le _
  rw [←geo, Nat.factorization_mul (sigma_pos _ _ (pow_ne_zero _ base.ne_zero)).ne' predpos.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd noPred,add_zero] at val
  exact val

private theorem single_copy_from_sixty_one {e : ℕ} (len : 107 ∣ e+1) (bound : e+1 ≤ 393216) :
    (sigma 1 (61^e)).factorization Q = 1 :=
  single_copy_of_prime_block length_one_hundred_seven_output_prime (by decide)
    (by decide) (by decide : 0<107) (by decide +kernel) (by decide) (by decide) len
    (bound.trans_lt (by decide : 393216<Q))

private theorem cofactor_supply_at_output {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v=65*v) :
    ∑ s ∈ v.primeFactors, (sigma 1 (s^v.factorization s)).factorization Q = v.factorization Q := by
  have bal := congrArg (fun n : ℕ => n.factorization Q) h
  change (61*sigma 1 v).factorization Q = (65*v).factorization Q at bal
  rw [Nat.factorization_mul (by decide) (sigma_pos _ _ hv.ne').ne',
    Nat.factorization_mul (by decide) hv.ne', Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬Q ∣ 61),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬Q ∣ 65), zero_add,zero_add] at bal
  rw [←bal, (isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hv.ne']
  exact (Nat.factorization_prod_apply (fun s hs => (sigma_pos _ _
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hs).ne_zero)).ne')).symm

/-- At most eleven primes in 5d and at most two primes one modulo three in d
exclude length multiples of 107 whenever the residual cofactor lies below
Nielsen's bound. The size hypothesis is explicit in this kernel statement. -/
theorem five_thirds_length_107_excluded_of_size {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) (size : d < (3^2*13^2)*62^65536) :
    ¬107 ∣ d.factorization 61+1 := by
  intro len
  obtain ⟨v,decomp,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have ceiling : v < 62^65536 := Nat.lt_of_mul_lt_mul_left (decomp ▸ size)
  have card := cofactor_support_card_add_three hv bal decomp
  have two := cofactor_at_most_two_primes_above_ten_pow_seventeen hv bal hs (by omega)
  obtain ⟨p,hpd,big,away,five,_,_,_⟩ := five_thirds_large_eighteenth_lift_of_card_le_eleven hd h hc small
  have outside : ¬p ∣ (3^2*13^2:ℕ) := fun dv => (show 3^2*13^2 < p from
    (by decide : 3^2*13^2 < 10^32).trans big).not_ge (Nat.le_of_dvd (by decide) dv)
  have mem := hpd
  rw [decomp, Nat.primeFactors_mul (by decide) hv.ne',mem_union] at mem
  have pv := mem.resolve_left (fun fixed => outside (Nat.dvd_of_mem_primeFactors fixed))
  rw [decomp, Nat.factorization_mul (by decide) hv.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd outside, zero_add] at five
  rw [same] at len
  have qmem : Q ∈ v.primeFactors := length_one_hundred_seven_forces_prime hv bal len
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv bal).2.2.2,hv.ne'⟩
  have npq : p ≠ Q := by rintro rfl; exact away (by decide)
  have p61 : p ≠ 61 := by omega
  have small_base {s : ℕ} (mem : s ∈ v.primeFactors) (sp : s ≠ p) (sq : s ≠ Q) : s ≤ 10^17 := by
    by_contra! large
    have sub : ({s,p,Q} : Finset ℕ) ⊆ v.primeFactors.filter (fun a => 10^17 < a) := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem,large⟩
      · exact mem_filter.mpr ⟨pv,(by decide : 10^17 < 10^32).trans big⟩
      · exact mem_filter.mpr ⟨qmem,by decide⟩
    have cnt : ({s,p,Q} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim sp (fun hq => sq (mem_singleton.mp hq)) : s ∉ ({p,Q} : Finset ℕ)),
        card_insert_of_notMem (by simpa only [mem_singleton] using npq : p ∉ ({Q} : Finset ℕ)),card_singleton]
    have le := (card_le_card sub).trans two
    rw [cnt] at le
    exact (by decide : ¬3≤2) le
  let w := fun s => (sigma 1 (s^v.factorization s)).factorization Q
  have others {s : ℕ} (mem : s ∈ v.primeFactors) (sp : s ≠ p) (s61 : s ≠ 61) : w s=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    by_cases sq : s=Q
    · subst s
      rw [Nat.dvd_iff_mod_eq_zero, sigma_prime_pow_mod_self length_one_hundred_seven_output_prime]
      decide
    · intro hdvd
      exact s61 (small_source hv mem (cofactor_exponents_mod_six hv bal hs mem) ceiling
        (small_base mem sp sq) hdvd)
  have whole : v.primeFactors.sum w = v.factorization Q := cofactor_supply_at_output hv bal
  have known : w 61=1 := single_copy_from_sixty_one len (component_length_bounds hv h61 ceiling).1
  have sub : ({61,p} : Finset ℕ) ⊆ v.primeFactors := by
    intro s mem
    rcases mem_insert.mp mem with rfl | other
    · exact h61
    · exact mem_singleton.mp other ▸ pv
  have pair : ({61,p} : Finset ℕ).sum w = v.primeFactors.sum w := by
    apply sum_subset sub
    intro s mem notmem
    exact others mem (fun eq => notmem (by simp [eq])) (fun eq => notmem (by simp [eq]))
  rw [sum_insert (by simpa only [mem_singleton] using p61.symm : 61 ∉ ({p} : Finset ℕ)), sum_singleton] at pair
  change w 61 + w p = v.primeFactors.sum w at pair
  rw [known, whole] at pair
  have minimum := FortyOneThreeLarge.four_le hv bal hs qmem
  have three : 3 ≤ w p := by omega
  have cube := (length_one_hundred_seven_output_prime.pow_dvd_iff_le_factorization
    (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors pv).ne_zero)).ne').mpr three
  exact length107_large_cubic_source_excluded hv bal pv ceiling big (cofactor_exponents_mod_six hv bal hs pv) five cube

/-- The original eleven-prime, two-residue witness excludes every length
at 61 divisible by 107. All other component exponents may vary. -/
theorem five_thirds_length_107_excluded {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) : ¬107 ∣ d.factorization 61+1 := by
  obtain ⟨v,decomp,hv,bal,_,_⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have card := cofactor_support_card_add_three hv bal decomp
  have bound := cofactor_lt_height_of_card_le_eight hv bal (by omega)
  apply five_thirds_length_107_excluded_of_size hd h hc small
  rw [decomp]
  exact Nat.mul_lt_mul_of_pos_left bound (by decide : 0 < 3^2*13^2)

end OddPerfect.FiveThirds
