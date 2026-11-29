module

public import OddPerfect.FiveThirdsSupplierChainClosure
public import OddPerfect.SpoofAbundancy
import all OddPerfect.FiveThirdsThreeHighClosure

/-!
# Rank from the ordinary squares above 1000

Exclude every ordinary prime base through 1000, every exponent length at 3
with a prime factor at most 97, and every support of size at most 160, under
the two-fourth-powers cap and exact 5. This module turns the first exclusion
into the rank bound.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

private def sieveDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]

/-- A finite cover of all primes in (1000,2153]. -/
private def cover157 : Finset ℕ := (Ioc 1000 2153).filter fun n =>
  sieveDivisors.all (fun k => decide (¬ k∣n))

private theorem cover157_mem {q : ℕ} (qp : q.Prime) (low : 1000<q) (up : q≤2153) : q∈cover157 := by
  apply mem_filter.mpr ⟨mem_Ioc.mpr ⟨low,up⟩,?_⟩
  apply List.all_eq_true.mpr
  intro k hk
  apply decide_eq_true
  have size : ∀ k∈sieveDivisors,1<k ∧ k≤1000 := by decide +kernel
  have bd := size k hk
  intro d
  have out := (Nat.dvd_prime qp).mp d
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem cover_cert : cover157.card=157 ∧
    1000*(∏q∈cover157,q)<1111*(∏q∈cover157,(q-1)) := by decide +kernel

private theorem rational_cut {a b : ℕ} (bpos : 0<b) (bound : 1000*a<1111*b) :
    (a:ℚ)/b<1111/1000 := by
  rw [div_lt_div_iff₀ (by exact_mod_cast bpos) (by norm_num)]
  exact_mod_cast (by simpa only [Nat.mul_comm a 1000] using bound : a*1000<1111*b)

set_option maxRecDepth 20000 in
private theorem rank_ceiling (T : Finset ℕ) (num : T.card≤157)
    (primes : ∀ q∈T,q.Prime) (low : ∀ q∈T,1000<q) :
    (∏q∈T,primeAbundancyLimit q)<(1111/1000:ℚ) := by
  have ub := prod_primeAbundancyLimit_le_of_cut (b:=2153) (by decide) T cover157 (num.trans cover_cert.1.ge)
    (by
      intro q hq
      obtain ⟨mem,away⟩ := mem_sdiff.mp hq
      exact le_of_not_ge (fun u => away (cover157_mem (primes q mem) (low q mem) u)))
    (by
      intro q hq
      have a := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hq).1).1
      exact ⟨by omega,a.2⟩)
  apply lt_of_le_of_lt ub
  have den : 0<∏q∈cover157,(q-1) := prod_pos (s:=cover157) (f:=fun q : ℕ => q-1) (fun q hq => by
    have := (mem_Ioc.mp (mem_filter.mp hq).1).1; omega)
  have upper := rational_cut den cover_cert.2
  simpa only [primeAbundancyLimit,prod_div_distrib,Nat.cast_prod] using upper

/-- Ordinary prime bases when the two possible high primes are 3 and p. -/
@[expose] def forkOrdinary (N p : ℕ) : Finset ℕ := N.primeFactors \ {3,5,p}

private theorem head_subset {N p : ℕ} (s : FiveThirdsSupplierChain N p) :
    ({3,5,p}:Finset ℕ)⊆N.primeFactors := by
  have m {q : ℕ} (nz : N.factorization q≠0) : q∈N.primeFactors := Finsupp.mem_support_iff.mpr nz
  have ph : p∈N.primeFactors.filter (fun q => 4≤N.factorization q) := s.highs ▸ (show p∈({3,p}:Finset ℕ) by simp)
  exact insert_subset (m (by have := s.three; omega)) (insert_subset (m (by rw [s.five]; decide))
    (singleton_subset_iff.mpr (mem_filter.mp ph).1))

/-- The product of the actual indices of the ordinary square components
exceeds 1111/1000, for arbitrary exponents of 3 and the supplier. -/
theorem FiveThirdsSupplierChain.ordinary_index_gt {N p : ℕ} (s : FiveThirdsSupplierChain N p) :
    (1111/1000:ℚ)<∏q∈forkOrdinary N p,componentAbundancy q 2 := by
  let f (q : ℕ) := componentAbundancy q (N.factorization q)
  let S := forkOrdinary N p
  let K : Finset ℕ := {3,5,p}
  have pmin := s.supplier_gt_ten_thousand
  have eq : (∏q∈N.primeFactors,f q)=2 := by
    apply prod_componentAbundancy_eq_two N.primeFactors id N.factorization
      (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
    have calcSum : formalSigma N.primeFactors id N.factorization=sigma 1 N := by
      trans ∏q∈N.primeFactors,sigma 1 (q^N.factorization q)
      · exact prod_congr rfl (fun q hq => (sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)).symm)
      · exact (isMultiplicative_sigma.multiplicative_factorization _ s.perfect.2.ne').symm
    rw [calcSum,sigma_one_apply]
    simpa only [id_eq,←Nat.prod_primeFactors_pow_factorization s.perfect.2.ne'] using
      (Nat.perfect_iff_sum_divisors_eq_two_mul s.perfect.2).mp s.perfect
  have head : (∏q∈K,f q) = f 3*(6/5)*f p := by
    have five : f 5=(6/5:ℚ) := by change componentAbundancy 5 (N.factorization 5)=_; rw [s.five]; decide +kernel
    simp [K,show 3≠p by omega,show 5≠p by omega,five,mul_assoc]
  have tail : (∏q∈S,f q)=∏q∈S,componentAbundancy q 2 := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨qm,out⟩ := mem_sdiff.mp hq
    simp only [mem_insert,mem_singleton,not_or] at out
    exact congrArg (componentAbundancy q) (s.square (Nat.dvd_of_mem_primeFactors qm)
      (Nat.prime_of_mem_primeFactors qm) out.1 out.2.1 out.2.2)
  have split : (∏q∈K,f q)*(∏q∈S,f q)=2 := by
    change (∏q∈({3,5,p}:Finset ℕ),f q)*(∏q∈N.primeFactors \ {3,5,p},f q)=2
    rw [mul_comm,prod_sdiff (head_subset s),eq]
  rw [head,tail] at split
  let I := ∏q∈S,componentAbundancy q 2
  have pos : 0<I := prod_pos fun _ _ => zero_lt_one.trans_le (one_le_componentAbundancy _ _)
  have hpPos : 0<f p := zero_lt_one.trans_le (one_le_componentAbundancy _ _)
  have pbound : f p≤10000/9999 := (comp_le_lim s.pPrime.one_lt).trans
    ((primeAbundancyLimit_antitone (by decide : 1<10000) pmin.le).trans_eq (by decide +kernel))
  have three : f 3 < 3/2 := by
    exact (componentAbundancy_lt_limit (by decide : 1<3) (N.factorization 3)).trans_eq (by norm_num)
  have headBound : f 3*(6/5)*f p < (3/2)*(6/5)*(10000/9999:ℚ) :=
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right three (by norm_num : (0:ℚ)<6/5)) hpPos).trans_le
      (mul_le_mul_of_nonneg_left pbound (by norm_num))
  change f 3*(6/5)*f p*I=2 at split
  have lb := mul_lt_mul_of_pos_right headBound pos
  rw [split] at lb
  change (1111/1000:ℚ) < I
  linarith only [lb]

/-- Any such candidate avoiding the ordinary primes through 1000 has at
least 161 distinct prime factors. -/
theorem FiveThirdsSupplierChain.rank_of_ordinary_above_thousand {N p : ℕ} (s : FiveThirdsSupplierChain N p)
    (large : ∀ q∈forkOrdinary N p,1000<q) : 161≤N.primeFactors.card := by
  by_contra! small
  let T := forkOrdinary N p
  have top : ({3,5,p}:Finset ℕ).card=3 := by
    have := s.supplier_gt_ten_thousand
    simp [show 3≠p by omega,show 5≠p by omega]
  have num : T.card≤157 := by
    change (N.primeFactors \ {3,5,p}).card≤157
    rw [card_sdiff_of_subset (head_subset s),top]
    omega
  have prime (q : ℕ) (hq : q∈T) : q.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
  have upper := rank_ceiling T num prime large
  have actual : (∏q∈T,componentAbundancy q 2)≤∏q∈T,primeAbundancyLimit q :=
    prod_le_prod₀ (fun q _ => zero_le_one.trans (one_le_componentAbundancy q 2))
      (fun q hq => comp_le_lim (prime q hq).one_lt)
  exact (not_lt_of_ge (s.ordinary_index_gt.le.trans actual)) upper

end OddPerfect.FiveThirds
