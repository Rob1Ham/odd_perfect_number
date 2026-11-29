module

public import OddPerfect.PerfectSquareLocalModulus
import all OddPerfect.PerfectSquareLocalModulus
import all OddPerfect.SquareCompletion
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Transfer of square-tail congruence tests between cores

BRANCH_MAP: ROOT. A single rejecting pair removes every core with those
residues. Only primes in unit classes need substitution. Dirichlet's theorem
supplies larger primes in each of those classes, preserving distinctness and
oddness. The divisor-sum congruence is homogeneous in the two core residues.
-/

public section
namespace OddPerfect.SquareTail
open ArithmeticFunction Finset

private theorem square_sigma (p : ℕ) (hp : p.Prime) : sigma 1 (p^2)=p^2+p+1 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [sum_range_succ]
  ring

/-- Move an odd square tail to a prescribed core while preserving both residues
and the exact number of its distinct prime bases. -/
theorem exists_odd_square_tail_with_same_residues {M D : ℕ} (mp : 0<M) (dp : 0<D) (u : ℕ) (up : 0<u)
    (uo : Odd u) (shape : ∀p∈u.primeFactors,u.factorization p=2)
    (allowed : ∀p∈u.primeFactors, p∣M → ¬p∣D) :
    ∃ v : ℕ, LocalSquareTail D v ∧ Odd v ∧ v ≡ u [MOD M] ∧
      sigma 1 v ≡ sigma 1 u [MOD M] ∧ v.primeFactors.card=u.primeFactors.card := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases one : u=1
    · subst u
      exact ⟨1,⟨by decide,by simp,by simp⟩,by decide,Nat.ModEq.refl _,Nat.ModEq.refl _,rfl⟩
    let q := u.minFac
    have qp := Nat.minFac_prime one
    have qu : q∣u := Nat.minFac_dvd u
    have qm := Nat.mem_primeFactors.mpr ⟨qp,qu,up.ne'⟩
    let r := ordCompl[q] u
    have rp : 0<r := Nat.ordCompl_pos q up.ne'
    have fresh : ¬q∣r := Nat.not_dvd_ordCompl qp up.ne'
    have eq : q^2*r=u := by
      conv_lhs => lhs; rhs; rw [←shape q qm]
      exact Nat.ordProj_mul_ordCompl_eq_self _ _
    have rd : r∣u := eq ▸ dvd_mul_left _ _
    have rs := (square_shape qp rp fresh).mp ((congrArg
      (fun n : ℕ => ∀p∈n.primeFactors,n.factorization p=2) eq).mpr shape)
    have small : r<u := by
      calc r=1*r := (one_mul _).symm
           _<q^2*r := Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ qp.one_lt (by decide)) rp
           _=u := eq
    have allow_r {p : ℕ} (hm : p∈r.primeFactors) := allowed p
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hm,(Nat.dvd_of_mem_primeFactors hm).trans rd,up.ne'⟩)
    obtain ⟨v,vt,vo,vm,sv,card⟩ := ih r small rp (Odd.of_dvd_nat uo rd) rs (fun _ hm => allow_r hm)
    obtain ⟨vp,cv,vshape⟩ := vt
    obtain ⟨P,prime,odd,noD,noV,pm⟩ :
        ∃ P : ℕ, P.Prime ∧ Odd P ∧ ¬P∣D ∧ ¬P∣v ∧ P≡q [MOD M] := by
      by_cases notunit : q∣M
      · exact ⟨q,qp,Odd.of_dvd_nat uo qu,allowed q qm notunit,
          fun hit => fresh ((vm.dvd_iff notunit).mp hit),Nat.ModEq.refl _⟩
      · obtain ⟨p,big,pr,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (max 2 (max D v)) mp.ne'
          (qp.coprime_iff_not_dvd.mpr notunit)
        have bound : max D v < p := (le_max_right 2 (max D v)).trans_lt big
        exact ⟨p,pr,pr.odd_of_ne_two (by have := (le_max_left 2 (max D v)).trans_lt big; omega),
          fun h => ((le_max_left D v).trans_lt bound).not_ge (Nat.le_of_dvd dp h),
          fun h => ((le_max_right D v).trans_lt bound).not_ge (Nat.le_of_dvd vp h),cong⟩
    have pc := prime.coprime_iff_not_dvd.mpr noV
    have sig : sigma 1 (P^2)≡sigma 1 (q^2) [MOD M] := by
      rw [square_sigma _ prime,square_sigma _ qp]
      exact ((pm.pow 2).add pm).add (Nat.ModEq.refl 1)
    refine ⟨P^2*v,⟨Nat.mul_pos (pow_pos prime.pos _) vp,
      Nat.coprime_mul_iff_right.mpr ⟨(prime.coprime_iff_not_dvd.mpr noD).symm.pow_right 2,cv⟩,
      (square_shape prime vp noV).mpr vshape⟩,(show Odd (P^2) from odd.pow).mul vo,?_,?_,?_⟩
    · exact eq ▸ (pm.pow 2).mul vm
    · calc sigma 1 (P^2*v)=sigma 1 (P^2)*sigma 1 v :=
             isMultiplicative_sigma.map_mul_of_coprime (pc.pow_left 2)
           _ ≡ sigma 1 (q^2)*sigma 1 r [MOD M] := sig.mul sv
           _ = sigma 1 (q^2*r) := (isMultiplicative_sigma.map_mul_of_coprime
             ((qp.coprime_iff_not_dvd.mpr fresh).pow_left 2)).symm
           _ = sigma 1 u := congrArg _ eq
    · calc (P^2*v).primeFactors.card=v.primeFactors.card+1 := square_card prime vp noV
           _=r.primeFactors.card+1 := by rw [card]
           _=(q^2*r).primeFactors.card := (square_card qp rp fresh).symm
           _=u.primeFactors.card := congrArg (fun n : ℕ => n.primeFactors.card) eq

/-- Existence of an odd coprime square tail passing the prescribed congruence. -/
@[expose] def HasOddLocalSquareTail (M C : ℕ) : Prop :=
  ∃ u : ℕ, LocalSquareTail C u ∧ Odd (C*u) ∧ sigma 1 (C*u) ≡ 2*(C*u) [MOD M]

private theorem transfer_from {M C D : ℕ} (mp : 0<M) (dp : Odd D)
    (same : ∀p : ℕ, p.Prime → p∣M → (p∣C ↔ p∣D))
    (pass : ∀ u : ℕ, sigma 1 C*sigma 1 u ≡ 2*(C*u) [MOD M] →
      sigma 1 D*sigma 1 u ≡ 2*(D*u) [MOD M])
    (localC : HasOddLocalSquareTail M C) : HasOddLocalSquareTail M D := by
  obtain ⟨u,⟨up,cop,shape⟩,odd,test⟩ := localC
  have positive : 0<D := Nat.pos_of_ne_zero (fun z => by subst D; simp at dp)
  have prime_ok (p : ℕ) (hm : p∈u.primeFactors) (pm : p∣M) : ¬p∣D := by
    have pr := Nat.prime_of_mem_primeFactors hm
    have no : ¬p∣C := pr.coprime_iff_not_dvd.mp (cop.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hm)).symm
    exact fun d => no ((same p pr pm).mpr d)
  obtain ⟨v,tail,vo,congr,sig,_⟩ := exists_odd_square_tail_with_same_residues mp positive u up (Odd.of_dvd_nat odd (dvd_mul_left _ _)) shape prime_ok
  refine ⟨v,tail,dp.mul vo,?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime cop] at test
  rw [isMultiplicative_sigma.map_mul_of_coprime tail.2.1]
  calc sigma 1 D*sigma 1 v ≡ sigma 1 D*sigma 1 u [MOD M] := sig.mul_left _
       _ ≡ 2*(D*u) [MOD M] := pass u test
       _ ≡ 2*(D*v) [MOD M] := (congr.symm.mul_left D).mul_left 2

/-- A common unit multiple of the core and divisor-sum residues preserves
the existence of a passing odd square tail at a fixed positive modulus. -/
theorem odd_local_square_tail_iff_of_unit_scale {M C D a : ℕ} (mp : 0<M)
    (co : Odd C) (od : Odd D) (unit : a.Coprime M) (hc : D≡a*C [MOD M])
    (hs : sigma 1 D≡a*sigma 1 C [MOD M]) :
    HasOddLocalSquareTail M C ↔ HasOddLocalSquareTail M D := by
  have same (p : ℕ) (pr : p.Prime) (pm : p∣M) : p∣C ↔ p∣D := by
    have np : ¬p∣a := pr.coprime_iff_not_dvd.mp (unit.coprime_dvd_right pm).symm
    rw [hc.dvd_iff pm,pr.dvd_mul]
    tauto
  have right (u : ℕ) : 2*(D*u)≡a*(2*(C*u)) [MOD M] := by
    convert (hc.mul_right u).mul_left 2 using 1
    ring
  have left (u : ℕ) : sigma 1 D*sigma 1 u≡a*(sigma 1 C*sigma 1 u) [MOD M] := by
    simpa only [Nat.mul_assoc] using hs.mul_right (sigma 1 u)
  constructor
  · exact transfer_from mp od same (fun u h => (left u).trans ((h.mul_left a).trans (right u).symm))
  · apply transfer_from mp co (fun p pr pm => (same p pr pm).symm)
    intro u h
    exact Nat.ModEq.cancel_left_of_coprime unit.symm ((left u).symm.trans (h.trans (right u)))

/-- A single rejecting residue pair excludes every odd core with that same
pair of core and divisor-sum residues. -/
theorem odd_local_square_tail_iff_of_congr {M C D : ℕ} (mp : 0<M) (co : Odd C) (od : Odd D)
    (hc : C≡D [MOD M]) (hs : sigma 1 C≡sigma 1 D [MOD M]) :
    HasOddLocalSquareTail M C ↔ HasOddLocalSquareTail M D := by
  apply odd_local_square_tail_iff_of_unit_scale (a:=1) mp co od (by simp)
  · simpa using hc.symm
  · simpa using hs.symm

/-- Rejection at one core rules out every genuine odd perfect square-tail
completion at a second odd core with the same two residues. -/
theorem no_odd_perfect_square_tail_of_rejecting_pair {M C D : ℕ}
    (mp : 0<M) (co : Odd C) (od : Odd D) (hc : C≡D [MOD M])
    (hs : sigma 1 C≡sigma 1 D [MOD M]) (reject : ¬HasOddLocalSquareTail M C) :
    ∀ v : ℕ, LocalSquareTail D v → Odd (D*v) → ¬(D*v).Perfect := by
  intro v tail odd perf
  apply reject
  apply (odd_local_square_tail_iff_of_congr mp co od hc hs).mpr
  refine ⟨v,tail,odd,?_⟩
  rw [sigma_one_apply,(Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf]

end OddPerfect.SquareTail

#print axioms OddPerfect.SquareTail.odd_local_square_tail_iff_of_congr
#print axioms OddPerfect.SquareTail.odd_local_square_tail_iff_of_unit_scale
#print axioms OddPerfect.SquareTail.no_odd_perfect_square_tail_of_rejecting_pair
