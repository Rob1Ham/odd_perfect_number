module

public import OddPerfect.PerfectLengthCapacity
public import OddPerfect.GeometricSquareClass
public import OddPerfect.Dickson
import OddPerfect.SteuerwaldFree

/-!
# Inert primes and the three-free part of exponent lengths

BRANCH_MAP: ROOT. Bound the number of prime factors of a perfect product
with exponents of the form 3^a−1 outside a varying coprime core. Finiteness
for odd perfect products follows when the number of core primes, the number
of inert divisor-sum primes of the core, and the valuation at three are bounded.
-/

public section
namespace OddPerfect.LengthRemainder

open ArithmeticFunction Finset

private theorem block_pos (b : ℕ) {m : ℕ} (hm : 0<m) : 0<geometricBlock b m := by
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨0,mem_range.mpr hm,by simp⟩

private theorem block_three (b : ℕ) : geometricBlock b 3=b^2+b+1 := by
  simp [geometricBlock,sum_range_succ]
  ring

/-- Removing powers of three from a geometric length factors off just the
corresponding values of the third cyclotomic polynomial. -/
theorem geometricBlock_three_factors (b m a : ℕ) :
    geometricBlock b (m*3^a) = geometricBlock b m *
      ∏ i∈range a, ((b^(m*3^i))^2 + b^(m*3^i) + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,←Nat.mul_assoc,geometricBlock_mul b (m*3^a) 3,ih,
      block_three,prod_range_succ,Nat.mul_assoc]

/-- Pure three-power lengths have no inert prime in their geometric sum. -/
theorem inert_not_dvd_geometricBlock_three_pow {r : ℕ} (pr : r.Prime) (hr : r%3=2)
    (b a : ℕ) : ¬r∣geometricBlock b (3^a) := by
  have eq := geometricBlock_three_factors b 1 a
  simp only [one_mul,geometricBlock, sum_range_one,pow_zero] at eq
  intro dv
  change r∣ ∑ i∈range (3^a),b^i at dv
  rw [eq] at dv
  obtain ⟨i,_,hit⟩ := (pr.prime.dvd_finsetProd_iff _).mp dv
  rcases prime_dvd_sq_add_self_add_one pr hit with h | h <;> omega

/-- The inert-prime valuation of the sum for any positive length equals
the valuation of its three-free remainder block. -/
theorem inert_geometricBlock_valuation {r : ℕ} (pr : r.Prime) (hr : r%3=2)
    (b : ℕ) {m : ℕ} (hm : 0<m) (a : ℕ) :
    (geometricBlock b (m*3^a)).factorization r = (geometricBlock b m).factorization r := by
  rw [geometricBlock_mul,Nat.factorization_mul (block_pos b hm).ne'
    (block_pos (b^m) (pow_pos (by decide) a)).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (inert_not_dvd_geometricBlock_three_pow pr hr _ _),add_zero]

/-- The product remaining after stripping powers of three from all component lengths. -/
@[expose] def remainderSigma (N : ℕ) : ℕ :=
  ∏ p∈N.primeFactors, geometricBlock p (ordCompl[3] (N.factorization p+1))

/-- Exact inert valuations hold simultaneously across all components, with no
restriction on the part of any length prime to three. -/
theorem inert_sigma_valuation {N r : ℕ} (hN : 0<N) (pr : r.Prime) (hr : r%3=2) :
    (sigma 1 N).factorization r = (remainderSigma N).factorization r := by
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hN.ne']
  change (∏ p∈N.primeFactors, sigma 1 (p^N.factorization p)).factorization r = _
  rw [remainderSigma,Nat.factorization_prod_apply (fun p hp => (sigma_pos 1 _ (pow_ne_zero _
      (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'),
    Nat.factorization_prod_apply (fun p _ => (block_pos p (Nat.ordCompl_pos 3 (Nat.succ_ne_zero _))).ne')]
  refine sum_congr rfl ?_
  intro p hp
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  change (geometricBlock p (N.factorization p+1)).factorization r = _
  have eq := inert_geometricBlock_valuation pr hr p
    (Nat.ordCompl_pos 3 (Nat.succ_ne_zero (N.factorization p))) ((N.factorization p+1).factorization 3)
  rwa [Nat.mul_comm (ordCompl[3] _) _,Nat.ordProj_mul_ordCompl_eq_self] at eq

/-- At an odd inert prime, perfectness transfers the exact remainder valuation
to the factorization of the number itself. -/
theorem inert_perfect_valuation {N r : ℕ} (hp : N.Perfect) (pr : r.Prime) (hr : r%3=2)
    (ne : r≠2) : N.factorization r=(remainderSigma N).factorization r := by
  have eq := inert_sigma_valuation hp.2 pr hr
  have s : sigma 1 N=2*N := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp
  rw [s,Nat.factorization_mul (by decide) hp.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun dv => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv)),
    zero_add] at eq
  exact eq

/-- Every prime component of U has length a power of three. Its exponent
and the size of its base may vary independently from component to component. -/
def PureThreeLengths (U : ℕ) : Prop :=
  ∀ p∈U.primeFactors, ∃ a : ℕ, U.factorization p+1=3^a

theorem inert_not_dvd_sigma_tail {U r : ℕ} (hU : 0<U) (shape : PureThreeLengths U)
    (pr : r.Prime) (hr : r%3=2) : ¬r∣sigma 1 U := by
  intro dv
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hU.ne'] at dv
  obtain ⟨p,hp,hit⟩ := (pr.prime.dvd_finsetProd_iff _).mp dv
  obtain ⟨a,len⟩ := shape p hp
  change r∣sigma 1 (p^U.factorization p) at hit
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp), len] at hit
  exact inert_not_dvd_geometricBlock_three_pow pr hr p a hit

/-- A single inert divisor-sum factor is incompatible modulo its square
with any coprime pure-three-length completion. -/
theorem pure_three_rejects_of_single_inert {C r U : ℕ} (cp : 0<C) (pr : r.Prime)
    (inert : r%3=2) (unit : ¬r∣2*C) (single : (sigma 1 C).factorization r=1)
    (up : 0<U) (cop : C.Coprime U) (pure : PureThreeLengths U) :
    ¬sigma 1 (C*U) ≡ 2*(C*U) [MOD r^2] := by
  have su := (sigma_pos 1 U up.ne').ne'
  have sc := (sigma_pos 1 C cp.ne').ne'
  have nz := (sigma_pos 1 (C*U) (Nat.mul_pos cp up).ne').ne'
  have sv : (sigma 1 (C*U)).factorization r=1 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,Nat.factorization_mul sc su,Finsupp.add_apply,
      single,Nat.factorization_eq_zero_of_not_dvd (inert_not_dvd_sigma_tail up pure pr inert)]
  intro bal
  have qdv : r∣sigma 1 (C*U) := by
    have hd := (pr.pow_dvd_iff_le_factorization nz (k:=1)).mpr sv.ge
    simpa using hd
  have ur : r∣U := by
    have dest := (bal.dvd_iff (dvd_pow_self r (by decide : 2≠0))).mp qdv
    rw [←Nat.mul_assoc] at dest
    exact (pr.dvd_mul.mp dest).resolve_left unit
  have val := pr.factorization_pos_of_dvd up.ne' ur
  obtain ⟨a,ha⟩ := pure r (Nat.mem_primeFactors.mpr ⟨pr,ur,up.ne'⟩)
  have v2 : 2≤U.factorization r := by
    cases a with
    | zero => simp at ha; omega
    | succ a =>
      rw [pow_succ] at ha
      have := pow_pos (by decide : 0<3) a
      omega
  have udv := (pr.pow_dvd_iff_le_factorization up.ne').mpr v2
  have rhs : r^2∣2*(C*U) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right udv C) 2
  have lhs := (bal.dvd_iff dvd_rfl).mpr rhs
  have := (pr.pow_dvd_iff_le_factorization nz).mp lhs
  omega

theorem split_tail_card_le_three {C U : ℕ} (hp : (C*U).Perfect) (cop : C.Coprime U)
    (shape : PureThreeLengths U) :
    (U.primeFactors.filter (fun p => p%3=1)).card ≤ (C*U).factorization 3 := by
  apply (card_le_card (t:=FiveThirds.splitLengthBases (C*U)) ?_).trans
    (FiveThirds.splitLengthBases_card_le_three hp)
  intro p hm
  obtain ⟨pu,rp⟩ := mem_filter.mp hm
  obtain ⟨pr,pdvd,up⟩ := Nat.mem_primeFactors.mp pu
  have Cz := (Nat.mul_ne_zero_iff.mp hp.2.ne').1
  have nd : ¬p∣C := pr.coprime_iff_not_dvd.mp (cop.coprime_dvd_right pdvd).symm
  have fac : (C*U).factorization p=U.factorization p := by
    rw [Nat.factorization_mul Cz up,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
  have inN := Nat.mem_primeFactors.mpr ⟨pr,pdvd.trans (dvd_mul_left U C),hp.2.ne'⟩
  obtain ⟨a,len⟩ := shape p pu
  have pos := pr.factorization_pos_of_dvd up pdvd
  have anz : a≠0 := by rintro rfl; simp at len; omega
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨inN,fac ▸ len ▸ dvd_pow_self 3 anz⟩,rp⟩

/-- Inert primes in the tail must come from the divisor sum of the core,
including the prime two if it occurs. -/
theorem inert_tail_mem_core_sigma {C U r : ℕ} (hp : (C*U).Perfect) (cop : C.Coprime U)
    (shape : PureThreeLengths U) (member : r∈U.primeFactors) (hr : r%3=2) :
    r∈(sigma 1 C).primeFactors := by
  obtain ⟨pr,rd,up⟩ := Nat.mem_primeFactors.mp member
  have bal : sigma 1 C*sigma 1 U=2*(C*U) := by
    rw [←isMultiplicative_sigma.map_mul_of_coprime cop,sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp
  have div : r∣sigma 1 C*sigma 1 U := bal ▸
    rd.trans ((dvd_mul_left U C).trans (dvd_mul_left (C*U) 2))
  have core := (pr.dvd_mul.mp div).resolve_right (inert_not_dvd_sigma_tail (Nat.pos_of_ne_zero up) shape pr hr)
  exact Nat.mem_primeFactors.mpr ⟨pr,core,(sigma_pos 1 C (Nat.mul_ne_zero_iff.mp hp.2.ne').1).ne'⟩

/-- Rank bound with the indicator for the prime three retained. -/
theorem primeFactors_card_le {C U : ℕ} (hp : (C*U).Perfect) (cop : C.Coprime U)
    (shape : PureThreeLengths U) :
    (C*U).primeFactors.card ≤ C.primeFactors.card +
      ((sigma 1 C).primeFactors.filter (fun r => r%3=2)).card +
      (C*U).factorization 3 + (if 3∣U then 1 else 0) := by
  let A := (sigma 1 C).primeFactors.filter (fun r => r%3=2)
  let B := U.primeFactors.filter (fun r => r%3=1)
  have bound : B.card ≤ (C*U).factorization 3 := split_tail_card_le_three hp cop shape
  have covers (r : ℕ) (hr : r∈U.primeFactors) : r=3 ∨ r∈A∪B := by
    by_cases eq : r=3
    · exact Or.inl eq
    by_cases one : r%3=1
    · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨hr,one⟩))
    have n3 : ¬3∣r := fun d => eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (Nat.prime_of_mem_primeFactors hr)).mp d).symm
    have two : r%3=2 := by omega
    exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨inert_tail_mem_core_sigma hp cop shape hr two,two⟩))
  have total : (C*U).primeFactors.card ≤ C.primeFactors.card+U.primeFactors.card := by
    obtain ⟨c,u⟩ := Nat.mul_ne_zero_iff.mp hp.2.ne'
    rw [Nat.primeFactors_mul c u]
    exact card_union_le _ _
  change (C*U).primeFactors.card ≤ C.primeFactors.card+A.card+(C*U).factorization 3+_
  have both := card_union_le A B
  by_cases h3 : 3∣U
  · have sub : U.primeFactors ⊆ insert 3 (A∪B) := fun r hr => mem_insert.mpr (covers r hr)
    have card := (card_le_card sub).trans (card_insert_le _ _)
    rw [ite_eq_left h3]
    omega
  · have sub : U.primeFactors ⊆ A∪B := fun r hr =>
      (covers r hr).resolve_left (fun eq => h3 (eq ▸ Nat.dvd_of_mem_primeFactors hr))
    have card := card_le_card sub
    rw [ite_eq_right h3]
    omega

/-- Finiteness permits the exceptional core and all tail exponents to vary.
Only the three count/valuation ceilings are fixed. -/
theorem finite_perfect_products (h t E : ℕ) :
    Set.Finite {N : ℕ | Odd N ∧ N.Perfect ∧ ∃ C U : ℕ, N=C*U ∧ C.Coprime U ∧
      PureThreeLengths U ∧ C.primeFactors.card≤h ∧
      ((sigma 1 C).primeFactors.filter (fun r => r%3=2)).card≤t ∧ N.factorization 3≤E} := by
  apply (dickson_finite (h+t+E+1)).subset
  rintro N ⟨odd,perf,C,U,rfl,cop,shape,hc,ht,he⟩
  refine ⟨odd,perf,?_⟩
  have rank := primeFactors_card_le perf cop shape
  split at rank <;> omega

/-- If three is already in the fixed core, its full valuation is fixed as
well. The family is finite without a separate valuation bound on the tail. -/
theorem finite_of_three_dvd_fixed_core {C : ℕ} (three : 3∣C) :
    Set.Finite {N : ℕ | Odd N ∧ N.Perfect ∧ ∃ U : ℕ, N=C*U ∧ C.Coprime U ∧
      PureThreeLengths U} := by
  apply (finite_perfect_products C.primeFactors.card
    ((sigma 1 C).primeFactors.filter (fun r => r%3=2)).card (C.factorization 3)).subset
  rintro N ⟨odd,perf,U,rfl,cop,shape⟩
  have no : ¬3∣U := Nat.prime_three.coprime_iff_not_dvd.mp (cop.coprime_dvd_left three)
  obtain ⟨cp,up⟩ := Nat.mul_ne_zero_iff.mp perf.2.ne'
  refine ⟨odd,perf,C,U,rfl,cop,shape,le_rfl,le_rfl,?_⟩
  rw [Nat.factorization_mul cp up,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,add_zero]

end OddPerfect.LengthRemainder
