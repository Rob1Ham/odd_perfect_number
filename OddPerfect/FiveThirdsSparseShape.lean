module

public import OddPerfect.FiveThirdsVariablePrefix
public import OddPerfect.FiveThirdsVariableShape
public import OddPerfect.FiveThirdsQuarticShape
import all OddPerfect.FiveThirdsVariableShape
import all OddPerfect.FiveThirdsSixtyOneFourLarge
import all OddPerfect.FiveThirdsSixtyOneFourthLengthThree
import all OddPerfect.FiveThirdsQuarticShape
import OddPerfect.FiveThirdsSupplierTargets
import OddPerfect.Reciprocity
import Mathlib.FieldTheory.Finite.Basic

/-!
# Sparse large-prime support with just the three specified exponents

BRANCH_MAP: ROOT. Closure target: rule out at most two additional high
exponents in the exact 5, 3², 13² case, for every exponent at 61.
This module supplies square and high support, the fifth-block supplier,
and the restrictions on every prime output of that block.
-/

public section

namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- All the ordinary squared components after 5, 3², 13² and the 61 component. -/
@[expose] def sparseSquares (N : ℕ) : Finset ℕ := variableResidual N \ variableExtraHigh N

/-- The square outputs allowed to contain 13. -/
@[expose] def sparseExceptional (N : ℕ) : Finset ℕ :=
  (sparseSquares N).filter fun x => 13∣x^2+x+1

/-- The fixed-prefix assumptions, with no restriction on residual size. -/
structure SparseShape (N : ℕ) : Prop where
  odd : Odd N
  perfect : N.Perfect
  five : N.factorization 5=1
  three : N.factorization 3=2
  thirteen : N.factorization 13=2

theorem SparseShape.even_residual {N p : ℕ} (s : SparseShape N) (hp : p∈variableResidual N) :
    Even (N.factorization p) ∧ 2≤N.factorization p := by
  obtain ⟨hm,ha⟩ := mem_sdiff.mp hp
  have he := even_away_five s.odd s.perfect s.five (p:=p) (fun eq => ha (by simp [eq]))
  have pos := (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd s.perfect.2.ne' (Nat.dvd_of_mem_primeFactors hm)
  exact ⟨he,by have := Nat.even_iff.mp he; omega⟩

theorem SparseShape.min_prime {N p : ℕ} (s : SparseShape N) (hp : p∈variableResidual N) : 23≤p := by
  have prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  by_contra! hsmall
  have h19 : p≤19 := by
    by_contra! hh
    exact (by decide +kernel : ∀ i∈Icc 20 22, ¬Nat.Prime i) p (mem_Icc.mpr ⟨hh,by omega⟩) prime
  let f (q : ℕ) := componentAbundancy q (N.factorization q)
  have lb := prod_le_prod_of_subset_of_one_le₀ (f:=f) (singleton_subset_iff.mpr hp)
    (fun q _ => zero_le_one.trans (one_le_componentAbundancy q _))
    (fun q _ _ => one_le_componentAbundancy q _)
  rw [prod_singleton] at lb
  have small := (componentAbundancy_antitone prime.pos h19 2).trans
    ((componentAbundancy_strictMono prime.pos).monotone (s.even_residual hp).2)
  exact (by decide +kernel : ¬componentAbundancy 19 2≤(2950753/2815321:ℚ))
    ((small.trans lb).trans (variable_index_bounds s.odd s.perfect s.five s.three s.thirteen).2)

theorem SparseShape.square {N x : ℕ} (s : SparseShape N) (hx : x∈sparseSquares N) :
    N.factorization x=2 ∧ x%3=2 ∧ 29≤x := by
  obtain ⟨hm,notHigh⟩ := mem_sdiff.mp hx
  obtain ⟨hn,ha⟩ := mem_sdiff.mp hm
  have prime := Nat.prime_of_mem_primeFactors hn
  have ⟨ev,low⟩ := s.even_residual hm
  have high : ¬4≤N.factorization x := fun hh => notHigh (mem_filter.mpr ⟨hn,ha,hh⟩)
  have he : N.factorization x=2 := by have := Nat.even_iff.mp ev; omega
  have h23 := s.min_prime hm
  have ne23 : x≠23 := by
    rintro rfl
    have seven := target s.perfect (by decide : Nat.Prime 23) he (by decide : Nat.Prime 7) (by decide) (by decide)
    exact (by decide : ¬23≤7) (s.min_prime (mem_sdiff.mpr ⟨seven,by decide⟩))
  have res0 : ¬3∣x := fun hd => (by omega : x≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp hd).symm
  have res1 : x%3≠1 := fun h => (by omega : x≠13)
    ((thirteen_unique_one_mod_three_square s.perfect s.five s.three s.thirteen).mp ⟨hn,he,h⟩)
  refine ⟨he,by omega,?_⟩
  by_contra! hh
  exact (by decide +kernel : ∀ i∈Icc 24 28, ¬Nat.Prime i) x (mem_Icc.mpr ⟨by omega,by omega⟩) prime

/-- The exact product splits into all high prime powers and all residual prime squares. -/
theorem SparseShape.product {N : ℕ} (s : SparseShape N) :
    (∏ p∈variableExtraHigh N, componentAbundancy p (N.factorization p)) *
      (∏ x∈sparseSquares N, componentAbundancy x 2)=variableIndex N := by
  let f (p : ℕ) := componentAbundancy p (N.factorization p)
  have sub : variableExtraHigh N⊆variableResidual N := fun p hp =>
    mem_sdiff.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  have small : (∏ x∈sparseSquares N,componentAbundancy x 2)=∏ x∈variableResidual N \ variableExtraHigh N,f x := by
    apply prod_congr rfl
    intro x hx
    simp [f,(s.square hx).1]
  change (∏ p∈variableExtraHigh N, f p)*_=_
  rw [small,mul_comm,prod_sdiff sub]
  rfl

private theorem sq_sigma {N x : ℕ} (s : SparseShape N) (hx : x∈sparseSquares N) :
    sigma 1 (x^N.factorization x)=x^2+x+1 := by
  rw [(s.square hx).1,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors
    (mem_sdiff.mp (mem_sdiff.mp hx).1).1)]
  simp [sum_range_succ,add_comm,add_left_comm,add_assoc]

theorem SparseShape.exceptional_card {N : ℕ} (s : SparseShape N) : (sparseExceptional N).card≤1 := by
  apply variable_thirteen_sources s.perfect s.three s.thirteen _ (fun p hp => (mem_sdiff.mp (mem_filter.mp hp).1).1)
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  rwa [sq_sigma s hm]

theorem sparse_no23_square_sum (x : ℕ) : ¬23∣x^2+x+1 := by
  intro hd
  have := prime_dvd_sq_add_self_add_one (by decide : Nat.Prime 23) hd
  omega

theorem SparseShape.square_support {N x q : ℕ} (s : SparseShape N) (hx : x∈sparseSquares N)
    (hq : q∈(x^2+x+1).primeFactors) : q=13 ∨ q=61 ∨ (q∈variableExtraHigh N ∧ q%3=1) := by
  have qp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hn3 : ¬3∣x^2+x+1 := by
    have hc : x ≡ 2 [MOD 3] := (s.square hx).2.1
    have hh := ((hc.pow 2).add hc).add (Nat.ModEq.refl (n:=3) 1)
    exact fun hh' => (by decide : ¬3∣2^2+2+1) ((hh.dvd_iff (dvd_refl 3)).mp hh')
  have hr := (prime_dvd_sq_add_self_add_one qp hd).resolve_left (fun eq => hn3 (eq ▸ hd))
  have xp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  have hm := target s.perfect xp (s.square hx).1 qp (qp.odd_of_ne_two (by omega)) (by
    simpa [sum_range_succ,add_comm,add_assoc,add_left_comm] using hd)
  by_cases h13 : q=13
  · exact Or.inl h13
  by_cases h61 : q=61
  · exact Or.inr (Or.inl h61)
  have ha : q∉({3,5,13,61}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton,not_or]; exact ⟨by omega,by omega,h13,h61⟩
  exact Or.inr (Or.inr ⟨split_large s.odd s.perfect s.five s.three s.thirteen hm ha hr,hr⟩)

theorem SparseShape.kept_support {N h k x q : ℕ} (s : SparseShape N) (cap : variableExtraHigh N⊆{h,k})
    (hx : x∈sparseSquares N) (hkeep : ¬k∣x^2+x+1) (hq : q∈(x^2+x+1).primeFactors) :
    q=13 ∨ q=61 ∨ q=h := by
  rcases s.square_support hx hq with h13|h61|⟨hh,_⟩ <;> try tauto
  have hm := cap hh
  simp only [mem_insert,mem_singleton] at hm
  exact Or.inr (Or.inr (hm.resolve_right (fun eq => hkeep (eq ▸ Nat.dvd_of_mem_primeFactors hq))))

private theorem SparseShape.regular_exact {N h k x : ℕ} (s : SparseShape N) (cap : variableExtraHigh N⊆{h,k})
    (hh : h≠61) (hk : k≠61) (hd : h≠k) (hx : x∈sparseSquares N) (hno : ¬13∣x^2+x+1) :
    let P := x^2+x+1
    P=h^(P.factorization h)*61^(P.factorization 61)*k^(P.factorization k) := by
  let P := x^2+x+1
  have sub : P.primeFactors⊆{h,61,k} := by
    intro q hq
    rcases s.square_support hx hq with h13|h61|⟨hm,_⟩
    · exact (hno (h13 ▸ Nat.dvd_of_mem_primeFactors hq)).elim
    · simp [h61]
    · have mem := cap hm
      simp only [mem_insert,mem_singleton] at mem ⊢
      tauto
  simpa [hh,hd,Ne.symm hk,mul_assoc] using (exact_support_product (Nat.succ_ne_zero _) sub)

theorem SparseShape.regular_grid {N h k x : ℕ} (s : SparseShape N) (cap : variableExtraHigh N⊆{h,k})
    (hh : h≠61) (hk : k≠61) (hd : h≠k) (hx : x∈sparseSquares N) (hno : ¬13∣x^2+x+1) :
    ∃ a b c : ℕ, x^2+x+1=h^a*61^b*k^c :=
  ⟨_,_,_,s.regular_exact cap hh hk hd hx hno⟩

theorem SparseShape.kept_grid {N h k x : ℕ} (s : SparseShape N) (cap : variableExtraHigh N⊆{h,k})
    (hh : h≠61) (hx : x∈sparseSquares N) (hno : ¬13∣x^2+x+1) (hkeep : ¬k∣x^2+x+1) :
    ∃ a b : ℕ, x^2+x+1=h^a*61^b := by
  let P := x^2+x+1
  have sub : P.primeFactors⊆{h,61} := by
    intro q hq
    have hs := s.kept_support cap hx hkeep hq
    have hn : q≠13 := fun e => hno (e ▸ Nat.dvd_of_mem_primeFactors hq)
    simp only [mem_insert,mem_singleton]
    tauto
  refine ⟨P.factorization h,P.factorization 61,?_⟩
  simpa [hh] using (exact_support_product (Nat.succ_ne_zero _) sub)

theorem SparseShape.removed_grid {N h k x : ℕ} (s : SparseShape N) (cap : variableExtraHigh N⊆{h,k})
    (hh : h≠61) (hk : k≠61) (hd : h≠k) (kp : k.Prime) (hx : x∈sparseSquares N)
    (hno : ¬13∣x^2+x+1) (hremove : k∣x^2+x+1) : ∃ a b c : ℕ, x^2+x+1=h^a*61^b*k^(c+1) := by
  let P := x^2+x+1
  have eq := s.regular_exact cap hh hk hd hx hno
  have pos := kp.factorization_pos_of_dvd (Nat.succ_ne_zero _) hremove
  refine ⟨P.factorization h,P.factorization 61,P.factorization k-1,?_⟩
  rw [Nat.sub_add_cancel pos]
  exact eq

/-- The named supplier p is always actual. The second high k is either
actual or the explicit dummy 23 when p is the only high component. -/
structure SparseSupplier (N p k : ℕ) : Prop where
  shape : SparseShape N
  hp : p.Prime
  kp : k.Prime
  pmin : 29≤p
  kmin : 23≤k
  p5 : p%5=1
  plen : 5∣N.factorization p+1
  p61 : p≠61
  k61 : k≠61
  ne : p≠k
  pmem : p∈variableExtraHigh N
  support : (k=23 ∧ variableExtraHigh N={p}) ∨ (k∈variableExtraHigh N ∧ variableExtraHigh N={p,k})

theorem SparseSupplier.cover {N p k : ℕ} (s : SparseSupplier N p k) : variableExtraHigh N⊆{p,k} := by
  rcases s.support with ⟨_,h⟩|⟨_,h⟩ <;> simp [h]

private theorem supply_five_length {p e : ℕ} (hp : p.Prime) (hne : p≠5) (he : Even e)
    (hd : 5∣sigma 1 (p^e)) : p%5=1 ∧ 5∣e+1 := by
  have p5 : Nat.Prime 5 := by decide
  let : Fact (Nat.Prime 5) := ⟨p5⟩
  have hn : (p : ZMod 5) ≠ 0 := fun eq =>
    hne ((Nat.prime_dvd_prime_iff_eq p5 hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp eq)).symm
  rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff hp p5] at hd
  have h1 : (p : ZMod 5)=1 := by
    by_contra hnot
    rw [ite_eq_right hnot] at hd
    have hg : orderOf (p : ZMod 5) ∣ 4 := ZMod.orderOf_dvd_card_sub_one hn
    have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.even_iff.mp he; omega : ¬2∣e+1)
    have cop : Nat.Coprime 4 (e+1) := h2.mul_left h2
    have hd1 := Nat.dvd_gcd hg hd
    rw [cop.gcd_eq_one,Nat.dvd_one] at hd1
    exact hnot (orderOf_eq_one_iff.mp hd1)
  rw [ite_eq_left h1] at hd
  exact ⟨(ZMod.natCast_eq_natCast_iff p 1 5).mp (by simpa using h1),hd⟩

/-- Outside the previously excluded five-divisible length at 61, a residual
high component must supply five and has length divisible by five. -/
theorem SparseShape.supplier {N : ℕ} (s : SparseShape N) (h61 : ¬5∣N.factorization 61+1) :
    ∃ p∈variableExtraHigh N, 29≤p ∧ p%5=1 ∧ 5∣N.factorization p+1 := by
  have p5 : Nat.Prime 5 := by decide
  have m5 : 5∈N.primeFactors := Finsupp.mem_support_iff.mpr (by
    change N.factorization 5≠0
    have := s.five
    omega)
  have hd : 5∣sigma 1 N := by
    rw [sigma_one_apply,(Nat.perfect_iff_sum_divisors_eq_two_mul s.perfect.2).mp s.perfect]
    exact (Nat.dvd_of_mem_primeFactors m5).trans (dvd_mul_left _ 2)
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ s.perfect.2.ne'] at hd
  obtain ⟨p,hm,hcomp⟩ := (p5.prime.dvd_finsetProd_iff _).mp hd
  have hp := Nat.prime_of_mem_primeFactors hm
  have ne5 : p≠5 := by
    rintro rfl
    change 5∣sigma 1 (5^N.factorization 5) at hcomp
    rw [s.five,sigma_one_apply_prime_pow p5] at hcomp
    exact (by decide : ¬5∣∑ j∈range (1+1),(5:ℕ)^j) hcomp
  obtain ⟨hmod,hlen⟩ := supply_five_length hp ne5 (even_away_five s.odd s.perfect s.five ne5) hcomp
  have out : p∉({3,5,13,61}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨by omega,ne5,by omega,fun eq => h61 (eq ▸ hlen)⟩
  have hsmall := s.min_prime (mem_sdiff.mpr ⟨hm,out⟩)
  refine ⟨p,mem_filter.mpr ⟨hm,out,by omega⟩,?_,hmod,hlen⟩
  by_contra! hl
  exact (by decide +kernel : ∀ i∈Icc 23 28, i%5=1 → ¬Nat.Prime i) p
    (mem_Icc.mpr ⟨hsmall,by omega⟩) hmod hp

theorem SparseShape.exists_supplier_pair {N : ℕ} (s : SparseShape N) (h61 : ¬5∣N.factorization 61+1)
    (cap : (variableExtraHigh N).card≤2) : ∃ p k, SparseSupplier N p k := by
  obtain ⟨p,pm,pmin,pmod,plen⟩ := s.supplier h61
  have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp pm).1
  have p61n : p≠61 := fun eq => (mem_filter.mp pm).2.1 (by simp [eq])
  by_cases sub : variableExtraHigh N⊆{p}
  · have hs : variableExtraHigh N={p} := Subset.antisymm sub (singleton_subset_iff.mpr pm)
    exact ⟨p,23,s,hp,by decide,pmin,by decide,pmod,plen,p61n,by decide,by omega,pm,Or.inl ⟨rfl,hs⟩⟩
  · obtain ⟨k,km,kn⟩ := not_subset.mp sub
    have hpk : p≠k := fun eq => kn (by simp [eq])
    obtain ⟨knm,ko,_⟩ := mem_filter.mp km
    have kmin := s.min_prime (mem_sdiff.mpr ⟨knm,ko⟩)
    have small : ({p,k}:Finset ℕ)⊆variableExtraHigh N := insert_subset pm (singleton_subset_iff.mpr km)
    have c2 : ({p,k}:Finset ℕ).card=2 := by simp [hpk]
    exact ⟨p,k,s,hp,Nat.prime_of_mem_primeFactors knm,pmin,kmin,pmod,plen,p61n,
      fun eq => ko (by simp [eq]),hpk,pm,Or.inr ⟨km,(eq_of_subset_of_card_le small (cap.trans c2.ge)).symm⟩⟩

/-- Every fifth-block prime outside five and 61 is an actual residual prime
one modulo five. Apart from the other high prime it is an actual prime square. -/
theorem SparseSupplier.output {N p k q : ℕ} (s : SparseSupplier N p k) (qp : q.Prime)
    (hd : q∣p^4+p^3+p^2+p+1) (q5 : q≠5) (q61 : q≠61) :
    q%5=1 ∧ 23≤q ∧ (q=k ∨ (q∈sparseSquares N ∧ N.factorization q=2 ∧ q%3=2)) := by
  have hd' : q ∣ sigma 1 (p^4) := by
    rw [sigma_one_apply_prime_pow s.hp]
    simpa [sum_range_succ,add_comm,add_assoc,add_left_comm] using hd
  have ⟨_,h5⟩ := fifth_sigma_target_order s.hp qp q5 hd'
  have hres : q%5=1 := by have := qp.one_lt; omega
  have qm : q∈N.primeFactors := length_target (k:=4) s.shape.perfect s.hp qp (qp.odd_of_ne_two (by omega))
    (by rwa [←sigma_one_apply_prime_pow s.hp]) s.plen
  have qa : q∉({3,5,13,61}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨by omega,q5,by omega,q61⟩
  have qr : q∈variableResidual N := mem_sdiff.mpr ⟨qm,qa⟩
  refine ⟨hres,s.shape.min_prime qr,?_⟩
  by_cases qk : q=k
  · exact Or.inl qk
  have qpn : q≠p := by
    rintro rfl
    rw [sigma_one_apply_prime_pow s.hp,geom_sum_succ] at hd'
    exact s.hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hd')
  have qs : q∈sparseSquares N := mem_sdiff.mpr ⟨qr,fun hh => by
    have h := s.cover hh
    simp only [mem_insert,mem_singleton] at h
    exact h.elim qpn qk⟩
  exact Or.inr ⟨qs,(s.shape.square qs).1,(s.shape.square qs).2.1⟩

/-- Literal inputs of the finite supplier certificate, including the mandatory
second-level output test whenever the first-level output is squared. -/
theorem SparseSupplier.block {N p k : ℕ} (s : SparseSupplier N p k) :
    ∀ q : ℕ, q.Prime → q∣p^4+p^3+p^2+p+1 → q≠5 → q≠61 → q%5=1 →
      23≤q ∧ (q=k ∨ (q%3=2 ∧ ∀ r : ℕ, r.Prime → r∣q^2+q+1 → r=13 ∨ r=61 ∨ r=p ∨ r=k)) := by
  intro q qp hd q5 q61 _
  obtain ⟨_,low,hq|⟨qs,_,hr⟩⟩ := s.output qp hd q5 q61
  · exact ⟨low,Or.inl hq⟩
  refine ⟨low,Or.inr ⟨hr,?_⟩⟩
  intro r rp rd
  rcases s.shape.square_support qs (Nat.mem_primeFactors.mpr ⟨rp,rd,Nat.succ_ne_zero _⟩) with h|h|⟨h,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by simpa only [mem_insert,mem_singleton] using s.cover h))

end OddPerfect.FiveThirds
