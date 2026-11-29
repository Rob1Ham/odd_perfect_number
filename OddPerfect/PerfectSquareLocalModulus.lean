module

public import OddPerfect.PerfectSquareCanonical
import all OddPerfect.Question
import all OddPerfect.SquareCompletion
import OddPerfect.SteuerwaldFree
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

/-!
# A single-modulus local-to-global test for square tails at a fixed core

BRANCH_MAP: ROOT. Closure argument: Exclude every fixed core with no perfect completion by one
local test, allowing both deficient and abundant candidates and any number
of distinct prime squares in the tail.

For s>1, a divisor sum dividing 2s is equal to 2s. Until a perfect prefix
is reached, the modulus σ(s) therefore forces another prime square.
Prime factors introduced by square divisor sums are 3 or one modulo 3,
and an initial congruence at a power of 3 bounds the latter bases.
-/

public section
namespace OddPerfect.SquareTail
open Finset ArithmeticFunction

/-- A positive product of distinct full prime squares coprime to its fixed core. -/
def LocalSquareTail (C u : ℕ) : Prop :=
  0<u ∧ C.Coprime u ∧ ∀ p∈u.primeFactors,u.factorization p=2

/-- A divisor of the tail consisting of full prime squares which completes C to a perfect number. -/
def HasPerfectSquareSubtail (C u : ℕ) : Prop :=
  ∃ v : ℕ, v∣u ∧ LocalSquareTail C v ∧ (C*v).Perfect

private def SquareTailAt (s u : ℕ) : Prop :=
  0<u ∧ s.Coprime u ∧ (∀ p∈u.primeFactors,u.factorization p=2) ∧ ¬HasPerfectSquareSubtail s u

private theorem prefix_not_perfect {s u : ℕ} (h : SquareTailAt s u) : ¬s.Perfect := by
  intro hp
  exact h.2.2.2 ⟨1,one_dvd _,⟨by decide,by simp,by simp⟩,by simpa using hp⟩

private theorem forcing_prime {s : ℕ} (hs : 1<s) (nonperfect : ¬s.Perfect) :
    ∃ q∈(sigma 1 s).primeFactors, ∀ u, s.Coprime u → 0<u →
      sigma 1 (s*u) ≡ 2*(s*u) [MOD sigma 1 s] → q∣u := by
  have bigger := self_lt_sigma_of_one_lt hs
  have sn : 0<sigma 1 s := by omega
  have tn : 0<2*s := by omega
  have unequal : sigma 1 s ≠ 2*s := by
    simpa only [Nat.perfect_iff_sum_divisors_eq_two_mul (show 0<s by omega),sigma_one_apply] using nonperfect
  have notdiv : ¬ sigma 1 s ∣ 2*s := by
    rintro ⟨k,hk⟩
    by_cases h2 : 2≤k
    · have h := Nat.mul_le_mul_left (sigma 1 s) h2
      omega
    · rcases (show k=0 ∨ k=1 by omega) with rfl | rfl <;> simp_all
  obtain ⟨q,more⟩ : ∃ q, (2*s).factorization q < (sigma 1 s).factorization q := by
    by_contra! le
    exact notdiv ((Nat.factorization_le_iff_dvd sn.ne' tn.ne').mp le)
  have qm : q∈(sigma 1 s).primeFactors := Finsupp.mem_support_iff.mpr (show (sigma 1 s).factorization q ≠ 0 by omega)
  refine ⟨q,qm,?_⟩
  intro u cp up congr
  have div : sigma 1 s∣2*s*u := by
    rw [Nat.mul_assoc]
    apply (congr.dvd_iff dvd_rfl).mp
    rw [isMultiplicative_sigma.map_mul_of_coprime cp]
    exact dvd_mul_right _ _
  have h := (Nat.factorization_le_iff_dvd sn.ne' (Nat.mul_pos tn up).ne').mpr div q
  rw [Nat.factorization_mul tn.ne' up.ne',Finsupp.add_apply] at h
  by_contra no
  rw [Nat.factorization_eq_zero_of_not_dvd no] at h
  omega

private def marked (T : Finset ℕ) (p : ℕ) := p∈T ∨ p%3=1

private noncomputable def credits (T : Finset ℕ) (u : ℕ) : Finset ℕ := by
  classical exact u.primeFactors.filter (marked T)

private def samples (s : ℕ) (T : Finset ℕ) (k : ℕ) : Prop :=
  ∀ M : ℕ, 0<M → ∃ u : ℕ, SquareTailAt s u ∧ (credits T u).card≤k ∧
    sigma 1 (s*u) ≡ 2*(s*u) [MOD M]

private theorem split_square {s q u : ℕ} (square : SquareTailAt s u) (qp : q.Prime) (qd : q∣u) :
    ∃ v, u=q^2*v ∧ ¬q∣v ∧ SquareTailAt (s*q^2) v ∧
      u.primeFactors=insert q v.primeFactors := by
  obtain ⟨up,cp,shape,noSub⟩ := square
  let v := ordCompl[q] u
  have vp : 0<v := Nat.ordCompl_pos q up.ne'
  have fresh : ¬q∣v := Nat.not_dvd_ordCompl qp up.ne'
  have qm := Nat.mem_primeFactors.mpr ⟨qp,qd,up.ne'⟩
  have fact : q^2*v=u := by
    conv_lhs => lhs; rhs; rw [←shape q qm]
    exact Nat.ordProj_mul_ordCompl_eq_self u q
  have vd : v∣u := fact ▸ dvd_mul_left _ _
  have cop : (s*q^2).Coprime v := Nat.coprime_mul_iff_left.mpr
    ⟨cp.coprime_dvd_right vd,(qp.coprime_iff_not_dvd.mpr fresh).pow_left 2⟩
  refine ⟨v,fact.symm,fresh,⟨vp,cop,(square_shape qp vp fresh).mp (fact ▸ shape),?_⟩,?_⟩
  · rintro ⟨w,wd,⟨wp,_,ws⟩,perf⟩
    have wq : ¬q∣w := fun hw => fresh (hw.trans wd)
    have div : q^2*w∣u := fact ▸ Nat.mul_dvd_mul_left _ wd
    exact noSub ⟨q^2*w,div,⟨Nat.mul_pos (pow_pos qp.pos _) wp,cp.coprime_dvd_right div,
      (square_shape qp wp wq).mpr ws⟩,by simpa only [Nat.mul_assoc] using perf⟩
  · exact fact ▸ square_support qp vp

private theorem sample_step {s : ℕ} {T : Finset ℕ} {k : ℕ}
    (hs : 1<s) (h3 : 3∈T) (front : ∀ p∈(sigma 1 s).primeFactors, marked T p)
    (approx : samples s T k) :
    0<k ∧ ∃ s', 1<s' ∧ (∀ p∈(sigma 1 s').primeFactors, marked T p) ∧ samples s' T (k-1) := by
  classical
  have sig := sigma_pos 1 s (by omega)
  obtain ⟨u,initial,cap,cg⟩ := approx (sigma 1 s) sig
  obtain ⟨q,qm,force⟩ := forcing_prime hs (prefix_not_perfect initial)
  have qp := Nat.prime_of_mem_primeFactors qm
  have good := front q qm
  have qu := force u initial.2.1 initial.1 cg
  have inU := Nat.mem_primeFactors.mpr ⟨qp,qu,initial.1.ne'⟩
  have markedU : q∈credits T u := mem_filter.mpr ⟨inU,good⟩
  have qs : s.Coprime q := initial.2.1.coprime_dvd_right qu
  refine ⟨(card_pos.mpr ⟨q,markedU⟩).trans_le cap,s*q^2,one_lt_mul_of_lt_of_le hs (Nat.one_le_pow _ _ qp.pos),?_,?_⟩
  · intro r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have rd := Nat.dvd_of_mem_primeFactors hr
    rw [isMultiplicative_sigma.map_mul_of_coprime (qs.pow_right 2)] at rd
    rcases rp.dvd_mul.mp rd with old | new
    · exact front r (Nat.mem_primeFactors.mpr ⟨rp,old,sig.ne'⟩)
    · rw [sigma_one_apply_prime_pow qp] at new
      have eq : (∑ i∈range (2+1),q^i)=q^2+q+1 := by simp [sum_range_succ]; ring
      rw [eq] at new
      rcases prime_dvd_sq_add_self_add_one rp new with rfl | split
      · exact Or.inl h3
      · exact Or.inr split
  · intro M mpos
    obtain ⟨U,tail,num,all⟩ := approx (sigma 1 s*M) (Nat.mul_pos sig mpos)
    have qU := force U tail.2.1 tail.1 (all.of_dvd (dvd_mul_right _ _))
    obtain ⟨v,fact,fresh,vt,primes⟩ := split_square tail qp qU
    have ce : credits T U=insert q (credits T v) := by
      simp only [credits,primes,filter_insert,ite_eq_left good]
    have no : q∉credits T v := fun h => fresh (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
    rw [ce,card_insert_of_notMem no] at num
    refine ⟨v,vt,by omega,?_⟩
    simpa only [Nat.mul_assoc,← fact] using all.of_dvd (dvd_mul_left M (sigma 1 s))

private theorem no_samples (k : ℕ) (T : Finset ℕ) (h3 : 3∈T) :
    ∀ s : ℕ, 1<s → (∀ p∈(sigma 1 s).primeFactors, marked T p) → ¬samples s T k := by
  induction k with
  | zero =>
    intro s hs front sample
    exact Nat.not_lt_zero _ (sample_step hs h3 front sample).1
  | succ k ih =>
    intro s hs front sample
    obtain ⟨_,s',hs',front',sample'⟩ := sample_step hs h3 front sample
    exact ih s' hs' front' sample'

private theorem bounded_split_of_congruence {C u : ℕ} (hc : 1<C) (tail : SquareTailAt C u)
    (cong : sigma 1 (C*u) ≡ 2*(C*u) [MOD 3^((2*C).factorization 3+2+1)]) :
    (u.primeFactors.filter (fun p => p%3=1)).card≤(2*C).factorization 3+2 := by
  obtain ⟨up,cp,shape,_⟩ := tail
  have hC0 : 0<2*C := by omega
  have su := sigma_pos 1 u up.ne'
  have eu : u.factorization 3≤2 := by
    by_cases three : 3∣u
    · exact (shape 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,three,up.ne'⟩)).le
    · rw [Nat.factorization_eq_zero_of_not_dvd three]; omega
  apply (one_mod_three_card_le_sigma up shape).trans
  by_contra! excess
  let d := 3^((2*C).factorization 3+2+1)
  have div : d∣sigma 1 u := (Nat.prime_three.pow_dvd_iff_le_factorization su.ne').mpr excess
  have dd : d∣2*C*u := by
    rw [Nat.mul_assoc]
    apply (cong.dvd_iff dvd_rfl).mp
    rw [isMultiplicative_sigma.map_mul_of_coprime cp]
    exact div.trans (dvd_mul_left _ _)
  have val := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.mul_pos hC0 up).ne').mp dd
  rw [Nat.factorization_mul hC0.ne' up.ne',Finsupp.add_apply] at val
  omega

/-- For each fixed core, one modulus forces every passing square tail to contain a
full-square divisor that actually completes the core to a perfect number. -/
theorem exists_modulus_forcing_perfect_square_subtail {C : ℕ} (hc : 1<C) :
    ∃ M : ℕ, 0<M ∧ ∀ u : ℕ, LocalSquareTail C u →
      sigma 1 (C*u) ≡ 2*(C*u) [MOD M] → HasPerfectSquareSubtail C u := by
  classical
  let T := insert 3 (sigma 1 C).primeFactors
  let j := (2*C).factorization 3+2
  let d := 3^(j+1)
  have dpos : 0<d := pow_pos (by decide) _
  by_contra! candidates
  apply no_samples (T.card+j) T (mem_insert_self ..) C hc
    (fun r hr => Or.inl (mem_insert_of_mem hr))
  intro M mp
  obtain ⟨u,⟨up,cp,shape⟩,cong,noSub⟩ := candidates (d*M) (Nat.mul_pos dpos mp)
  have tail : SquareTailAt C u := ⟨up,cp,shape,noSub⟩
  have split := bounded_split_of_congruence hc tail (cong.of_dvd (dvd_mul_right d M))
  have cover : credits T u ⊆ T ∪ u.primeFactors.filter (fun p => p%3=1) := by
    intro r hr
    obtain ⟨ru,z⟩ := mem_filter.mp hr
    rcases z with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨ru,h⟩)
  have cap := (card_le_card cover).trans (card_union_le _ _)
  exact ⟨u,tail,cap.trans (Nat.add_le_add_left split _),cong.of_dvd (dvd_mul_left M d)⟩

private theorem sigma_eq_two_mul {n : ℕ} (hp : n.Perfect) : sigma 1 n=2*n := by
  rw [sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp

/-- Local solvability at every modulus is equivalent to an actual perfect
completion for this core, permitting a different candidate at every modulus. -/
theorem all_moduli_iff_perfect_square_completion {C : ℕ} (hc : 1<C) :
    (∀ M : ℕ, 0<M → ∃ u : ℕ, LocalSquareTail C u ∧ sigma 1 (C*u) ≡ 2*(C*u) [MOD M]) ↔
      ∃ v : ℕ, LocalSquareTail C v ∧ (C*v).Perfect := by
  constructor
  · intro solve
    obtain ⟨M,mp,h⟩ := exists_modulus_forcing_perfect_square_subtail hc
    obtain ⟨u,tail,cg⟩ := solve M mp
    obtain ⟨v,_,vt,perf⟩ := h u tail cg
    exact ⟨v,vt,perf⟩
  · rintro ⟨v,vt,perf⟩ M _
    exact ⟨v,vt,by rw [sigma_eq_two_mul perf]⟩

/-- In the odd version the congruence witnesses themselves must be odd.
A perfect subcompletion inherits oddness from the candidate it divides. -/
theorem all_moduli_iff_odd_perfect_square_completion {C : ℕ} (hc : 1<C) :
    (∀ M : ℕ, 0<M → ∃ u : ℕ, LocalSquareTail C u ∧ Odd (C*u) ∧
      sigma 1 (C*u) ≡ 2*(C*u) [MOD M]) ↔
      ∃ v : ℕ, LocalSquareTail C v ∧ Odd (C*v) ∧ (C*v).Perfect := by
  constructor
  · intro solve
    obtain ⟨M,mp,h⟩ := exists_modulus_forcing_perfect_square_subtail hc
    obtain ⟨u,tail,odd,cg⟩ := solve M mp
    obtain ⟨v,vd,vt,perf⟩ := h u tail cg
    exact ⟨v,vt,Odd.of_dvd_nat odd (Nat.mul_dvd_mul_left C vd),perf⟩
  · rintro ⟨v,vt,odd,perf⟩ M _
    exact ⟨v,vt,odd,by rw [sigma_eq_two_mul perf]⟩

/-- Strictly deficient candidates cannot contain a perfect divisor. -/
theorem exists_modulus_excluding_deficient_square_tails {C : ℕ} (hc : 1<C) :
    ∃ M : ℕ, 0<M ∧ ∀ u : ℕ, 0<u → C.Coprime u →
      (∀ p∈u.primeFactors,u.factorization p=2) → sigma 1 (C*u)<2*(C*u) →
      ¬sigma 1 (C*u) ≡ 2*(C*u) [MOD M] := by
  obtain ⟨M,mp,h⟩ := exists_modulus_forcing_perfect_square_subtail hc
  refine ⟨M,mp,?_⟩
  intro u up cp sh defic cg
  obtain ⟨v,vd,_,perf⟩ := h u ⟨up,cp,sh⟩ cg
  have pos := Nat.mul_pos (show 0<C by omega) up
  have mono := Nat.abundancyIndex_le_of_dvd pos.ne' (Nat.mul_dvd_mul_left C vd)
  rw [Nat.abundancyIndex,Nat.abundancyIndex,←sigma_one_apply,←sigma_one_apply,
    sigma_eq_two_mul perf] at mono
  have pv : (0:ℚ)<(C*v : ℕ) := by exact_mod_cast perf.2
  have pu : (0:ℚ)<(C*u : ℕ) := by exact_mod_cast pos
  have eq : (((2*(C*v) : ℕ):ℚ)/(C*v:ℕ))=2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_div_cancel_right₀ 2 pv.ne'
  rw [eq,le_div_iff₀ pu] at mono
  exact defic.not_ge (by exact_mod_cast mono)

/-- The full odd perfect number question as a local solvability statement.
The canonical core is fixed before the modulus is chosen. -/
theorem existsOddPerfect_iff_fixed_core_all_moduli :
    OddPerfect.existsOddPerfect ↔ ∃ C : ℕ, 1<C ∧ Odd C ∧
      (∀ p ∈ C.primeFactors, C.factorization p ≠ 2) ∧
      ∀ M : ℕ, 0<M → ∃ u : ℕ, LocalSquareTail C u ∧ Odd (C*u) ∧
        sigma 1 (C*u) ≡ 2*(C*u) [MOD M] := by
  constructor
  · rintro ⟨N,odd,perf⟩
    have gt := fixedPart_gt_one_of_odd_perfect odd perf
    have eq := fixedPart_mul_squarePart odd.pos.ne'
    have co : Odd (fixedPart N) := odd.of_dvd_nat ⟨squarePart N,eq.symm⟩
    refine ⟨fixedPart N,gt,co,fun p _ => fixedPart_no_two N p,
      (all_moduli_iff_odd_perfect_square_completion gt).mpr ?_⟩
    exact ⟨squarePart N,⟨squarePart_pos N,fixedPart_coprime_squarePart N,
      fun _ hm => squarePart_all_two hm⟩,by rwa [eq],by rwa [eq]⟩
  · rintro ⟨C,hc,_,_,localSol⟩
    obtain ⟨u,_,odd,perf⟩ := (all_moduli_iff_odd_perfect_square_completion hc).mp localSol
    exact ⟨C*u,odd,perf⟩

end OddPerfect.SquareTail
