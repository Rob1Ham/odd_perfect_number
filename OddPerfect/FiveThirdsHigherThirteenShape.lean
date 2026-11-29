module

public import OddPerfect.FiveThirdsHigherThirteenSplit
public import OddPerfect.FiveThirdsSparseShape
public import OddPerfect.FiveThirdsVariableClosure
import OddPerfect.FiveThirdsSupplierTargets
import all OddPerfect.FiveThirdsVariableClosure
import all OddPerfect.FiveThirdsVariableShape
import all OddPerfect.FiveThirdsSixtyOneFourLarge
import all OddPerfect.FiveThirdsSixtyOneFourthLengthThree
import all OddPerfect.FiveThirdsQuarticShape

/-!
# The inert squares when the 13-component has higher exponent

Rule out every odd perfect number with exact 5 and 3² and fewer than three
distinct prime fourth powers, without a condition on the exponent at 13.
-/

public section

namespace OddPerfect.FiveThirds

open Finset ArithmeticFunction

/-- All inert primes in the square tail, after removing the Euler prime 5. -/
@[expose] def higherInert (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter fun x => x≠5 ∧ x%3=2

/-- The inert squares whose divisor sums contain the squared split prime. -/
@[expose] def higherExceptional (N r : ℕ) : Finset ℕ :=
  (higherInert N).filter fun x => r∣x^2+x+1

private theorem in_split_set {N p r q : ℕ} (s : HigherThirteenSplit N p r)
    (hq : q∈N.primeFactors) (res : q%3=1) : q=13 ∨ q=p ∨ q=r := by
  have hm : q∈(N.primeFactors.filter fun z => z%3=1) := mem_filter.mpr ⟨hq,res⟩
  rw [s.splits] at hm
  simpa only [mem_insert,mem_singleton] using hm

theorem HigherThirteenSplit.square {N p r x : ℕ} (s : HigherThirteenSplit N p r) (hx : x∈higherInert N) :
    x.Prime ∧ 7≤x ∧ x%3=2 ∧ N.factorization x=2 := by
  obtain ⟨inN,ne5,res⟩ := mem_filter.mp hx
  have prime := Nat.prime_of_mem_primeFactors inN
  have odd := s.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors inN)
  have floor : 7≤x := by have := Nat.odd_iff.mp odd; omega
  have ne13 : x≠13 := by omega
  have nep : x≠p := by have := s.p15; omega
  have notHigh : ¬4≤N.factorization x := by
    intro h
    have hm : x∈(N.primeFactors.filter fun z => 4≤N.factorization z) := mem_filter.mpr ⟨inN,h⟩
    rw [s.highs] at hm
    simp [ne13,nep] at hm
  have ev := Nat.even_iff.mp (even_away_five s.odd s.perfect s.h5 ne5)
  have pos := prime.factorization_pos_of_dvd s.perfect.2.ne' (Nat.dvd_of_mem_primeFactors inN)
  exact ⟨prime,floor,res,by omega⟩

private theorem higher_square_output {N p r x q : ℕ} (s : HigherThirteenSplit N p r) (hx : x∈higherInert N)
    (qp : q.Prime) (hd : q∣x^2+x+1) : q=13 ∨ q=p ∨ q=r := by
  obtain ⟨prime,_,res,ex⟩ := s.square hx
  have hn3 : ¬3∣x^2+x+1 := by
    have hc : x ≡ 2 [MOD 3] := res
    have eq := ((hc.pow 2).add hc).add (Nat.ModEq.refl (n:=3) 1)
    exact fun div => (by decide : ¬3∣2^2+2+1) ((eq.dvd_iff (dvd_refl 3)).mp div)
  have hq3 := (prime_dvd_sq_add_self_add_one qp hd).resolve_left (fun e => hn3 (e ▸ hd))
  have qo := qp.odd_of_ne_two (by omega)
  have qm := target s.perfect prime ex qp qo (by
    simpa [sum_range_succ,add_comm,add_assoc,add_left_comm] using hd)
  exact in_split_set s qm hq3

theorem HigherThirteenSplit.exceptional_card {N p r : ℕ} (s : HigherThirteenSplit N p r) :
    (higherExceptional N r).card≤2 := by
  rw [←s.rSquare]
  apply card_le_factorization_of_sigma_sources s.perfect (s.rPrime.odd_of_ne_two (by have := s.r3; omega))
    s.rPrime _ ((filter_subset _ _).trans (filter_subset _ _))
  intro x hx
  obtain ⟨hm,hd⟩ := mem_filter.mp hx
  obtain ⟨prime,_,_,ex⟩ := s.square hm
  rw [ex,sigma_one_apply_prime_pow prime]
  simpa [sum_range_succ,add_comm,add_assoc,add_left_comm] using hd

theorem HigherThirteenSplit.grid {N p r x : ℕ} (s : HigherThirteenSplit N p r)
    (hx : x∈higherInert N) (exc : x∉higherExceptional N r) :
    ∃ a b : ℕ, x^2+x+1=13^a*p^b := by
  let P := x^2+x+1
  have sub : P.primeFactors⊆{13,p} := by
    intro q hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    rcases higher_square_output s hx (Nat.prime_of_mem_primeFactors hq) hd with e|e|e
    · simp [e]
    · simp [e]
    · exact (exc (mem_filter.mpr ⟨hx,e ▸ hd⟩)).elim
  exact ⟨P.factorization 13,P.factorization p,by
    simpa [Ne.symm s.p13] using exact_support_product (Nat.succ_ne_zero _) sub⟩

theorem HigherThirteenSplit.block {N p r : ℕ} (s : HigherThirteenSplit N p r) :
    ∀ q : ℕ, q.Prime → q≠5 → q∣p^4+p^3+p^2+p+1 →
      (q%3=1 → q=r) ∧ (q%3≠1 → ∀ t : ℕ, t.Prime → t∣q^2+q+1 → t≠13 → t≠p → t=r) := by
  intro q qp q5 hd
  have hd' : q∣sigma 1 (p^4) := by rw [sigma_one_apply_prime_pow s.pPrime]; simpa [sum_range_succ,add_comm,add_assoc,add_left_comm] using hd
  obtain ⟨_,hfive⟩ := fifth_sigma_target_order s.pPrime qp q5 hd'
  have res : q%5=1 := by have := qp.one_lt; omega
  have qm := length_target (k:=4) s.perfect s.pPrime qp (qp.odd_of_ne_two (by omega))
    (by rwa [←sigma_one_apply_prime_pow s.pPrime]) s.pLen
  have ne13 : q≠13 := by omega
  have nep : q≠p := by
    rintro rfl
    rw [sigma_one_apply_prime_pow s.pPrime,geom_sum_succ] at hd'
    exact s.pPrime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hd')
  constructor
  · intro one
    exact ((in_split_set s qm one).resolve_left ne13).resolve_left nep
  · intro notOne t tp td tn13 tnp
    have ne3 : q≠3 := by omega
    have nq : ¬3∣q := fun div => ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp div).symm
    have hr : q%3=2 := by omega
    have member : q∈higherInert N := mem_filter.mpr ⟨qm,q5,hr⟩
    exact ((higher_square_output s member tp td).resolve_left tn13).resolve_left tnp


/-- After completing the 5- and 3-components, every remaining component has
strictly smaller index than its limiting factor. -/
theorem HigherThirteenSplit.index {N p r : ℕ} (s : HigherThirteenSplit N p r) :
    (180/169:ℚ) < primeAbundancyLimit p*primeAbundancyLimit r*(∏ x∈higherInert N,primeAbundancyLimit x) := by
  let K : Finset ℕ := {3,5}
  let D := N.primeFactors \ K
  let F := higherInert N
  have m {q : ℕ} (v : N.factorization q≠0) : q∈N.primeFactors :=
    Finsupp.mem_support_iff.mpr v
  have m13 : 13∈N.primeFactors := m (by have := s.h13; omega)
  have ksub : K⊆N.primeFactors :=
    insert_subset (m (by rw [s.h3]; decide)) (singleton_subset_iff.mpr (m (by rw [s.h5]; decide)))
  have strict : K⊂N.primeFactors := Finset.ssubset_iff_subset_ne.mpr
    ⟨ksub,fun eq => (by decide : 13∉K) (eq ▸ m13)⟩
  have std : formalSigma N.primeFactors id N.factorization = sigma 1 N := by
    trans ∏ q∈N.primeFactors,sigma 1 (q^N.factorization q)
    · exact prod_congr rfl (fun q hq => (sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)).symm)
    · exact (isMultiplicative_sigma.multiplicative_factorization _ s.perfect.2.ne').symm
  have balance : formalSigma N.primeFactors id N.factorization=2*∏ q∈N.primeFactors,id q^N.factorization q := by
    rw [std,sigma_one_apply]
    simpa only [id_eq,←Nat.prod_primeFactors_pow_factorization s.perfect.2.ne'] using
      (Nat.perfect_iff_sum_divisors_eq_two_mul s.perfect.2).mp s.perfect
  have raw := (formal_partial_abundancy_bounds N.primeFactors K strict id N.factorization
    (fun q hq => (Nat.prime_of_mem_primeFactors hq).one_lt)
    (fun _ hq => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)) balance).2
  simp only [id_eq] at raw
  have fix : (∏ q∈K,componentAbundancy q (N.factorization q))=(26/15:ℚ) := by
    simp only [K,prod_insert (by decide : 3∉({5}:Finset ℕ)),prod_singleton,s.h3,s.h5]
    decide +kernel
  have lim : (∏q∈D,(q:ℚ)/((q:ℚ)-1))=∏q∈D,primeAbundancyLimit q := by
    apply prod_congr rfl
    intro q hq
    simp [primeAbundancyLimit,Nat.cast_sub (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1).one_lt.le]
  change 2<(∏q∈K,componentAbundancy q (N.factorization q))*(∏q∈D,(q:ℚ)/((q:ℚ)-1)) at raw
  rw [fix,lim] at raw
  have Fsub : F⊆D := by
    intro q hq
    obtain ⟨mem,ne5,res⟩ := mem_filter.mp hq
    exact mem_sdiff.mpr ⟨mem,by simp only [K,mem_insert,mem_singleton,not_or]; exact ⟨by omega,ne5⟩⟩
  have cover : ∀ q∈D \ F, q∈([13,p,r]:List ℕ) := by
    intro q hq
    obtain ⟨d,away⟩ := mem_sdiff.mp hq
    obtain ⟨mem,notIn⟩ := mem_sdiff.mp d
    simp only [K,mem_insert,mem_singleton,not_or] at notIn
    have qp := Nat.prime_of_mem_primeFactors mem
    have not0 : ¬3∣q := fun hd => notIn.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp hd).symm
    have not2 : q%3≠2 := fun h => away (mem_filter.mpr ⟨mem,notIn.2,h⟩)
    have out := in_split_set s mem (by omega)
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using out
  have pos : ∀ q∈([13,p,r]:List ℕ),1<q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · decide
    rcases List.mem_cons.mp hq with rfl|hq
    · exact s.pPrime.one_lt
    rw [List.mem_singleton.mp hq]
    exact s.rPrime.one_lt
  have ub := covered_limits _ _ cover pos
  change (∏q∈D \ F,primeAbundancyLimit q)≤primeAbundancyLimit 13*(primeAbundancyLimit p*(primeAbundancyLimit r*1)) at ub
  rw [mul_one,show primeAbundancyLimit 13=(13/12:ℚ) by decide +kernel] at ub
  have nonneg : 0≤∏q∈F,primeAbundancyLimit q := prod_nonneg fun q _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have top := mul_le_mul_of_nonneg_right ub nonneg
  rw [prod_sdiff Fsub] at top
  have fin := raw.trans_le (mul_le_mul_of_nonneg_left top (by norm_num))
  change 180/169<primeAbundancyLimit p*primeAbundancyLimit r*(∏q∈F,primeAbundancyLimit q)
  linarith only [fin]

end OddPerfect.FiveThirds
