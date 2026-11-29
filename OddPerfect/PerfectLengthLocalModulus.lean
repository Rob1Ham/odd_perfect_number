module

public import OddPerfect.PerfectLengthRemainder
import all OddPerfect.PerfectLengthRemainder
import all OddPerfect.PerfectSquareLocalModulus
import OddPerfect.ReciprocalValuation
import Mathlib.Algebra.Order.Ring.Abs

/-!
# A local-to-global criterion with unrestricted three-power lengths

BRANCH_MAP: ROOT. Exclude all pure-three-length tails by one local test if
the fixed core is a multiple of three with no odd perfect completion.
For any passing tail the stronger conclusion identifies an actual perfect
completion using a unitary divisor, retaining every selected prime exponent.
-/

public section
namespace OddPerfect.LengthRemainder
open ArithmeticFunction Finset

/-- A unitary subproduct using whole components of the tail. -/
def HasPerfectLengthSubtail (s u : ℕ) : Prop :=
  ∃ v w : ℕ, u=v*w ∧ v.Coprime w ∧ PureThreeLengths v ∧ (s*v).Perfect

private def BadTail (s u : ℕ) : Prop :=
  0<u ∧ s.Coprime u ∧ PureThreeLengths u ∧ ¬HasPerfectLengthSubtail s u

private def budget (T : Finset ℕ) (u : ℕ) :=
  (u.primeFactors∩T).card + (sigma 1 u).factorization 3

private def Sample (s : ℕ) (T : Finset ℕ) (k m : ℕ) :=
  ∃ u : ℕ, BadTail s u ∧ budget T u≤k ∧ sigma 1 (s*u) ≡ 2*(s*u) [MOD m]

private theorem lower_mod {s k M m : ℕ} {T : Finset ℕ} (d : m∣M) (h : Sample s T k M) :
    Sample s T k m := by
  obtain ⟨u,hu,cap,cg⟩ := h
  exact ⟨u,hu,cap,cg.of_dvd d⟩

private theorem persistent_choice (D : Finset ℕ) (P : ℕ→ℕ→Prop)
    (restrict : ∀ e m n, m∣n → P e n → P e m)
    (exists_at : ∀ m : ℕ, 0<m → ∃e∈D, P e m) : ∃ e∈D, ∀m : ℕ, 0<m → P e m := by
  classical
  by_contra! no
  choose! f pos fails using no
  obtain ⟨e,ed,ok⟩ := exists_at (∏ e∈D,f e) (prod_pos (fun e he => pos e he))
  exact fails e ed (restrict e (f e) _ (dvd_prod_of_mem _ ed) ok)

private theorem component_support {q e v : ℕ} (qp : q.Prime) (ep : 0<e) (vp : 0<v) :
    (q^e*v).primeFactors=insert q v.primeFactors := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ qp.ne_zero) vp.ne',
    Nat.primeFactors_prime_pow ep.ne' qp,singleton_union]

private theorem component_shape {q e v : ℕ} (qp : q.Prime) (ep : 0<e) (vp : 0<v)
    (fresh : ¬q∣v) (len : ∃a : ℕ,e+1=3^a) :
    PureThreeLengths (q^e*v) ↔ PureThreeLengths v := by
  simp only [PureThreeLengths,component_support qp ep vp,mem_insert,Nat.factorization_mul
    (pow_ne_zero e qp.ne_zero) vp.ne',qp.factorization_pow,Finsupp.add_apply]
  constructor
  · intro h r hr
    have nr : r≠q := fun eq => fresh (eq ▸ Nat.dvd_of_mem_primeFactors hr)
    simpa [Finsupp.single_eq_of_ne nr] using h r (Or.inr hr)
  · intro h r hr
    rcases hr with rfl|hr
    · simpa [Nat.factorization_eq_zero_of_not_dvd fresh] using len
    · have nr : r≠q := fun eq => fresh (eq ▸ Nat.dvd_of_mem_primeFactors hr)
      simpa [Finsupp.single_eq_of_ne nr] using h r hr

private theorem remove_component {s u q : ℕ} (bad : BadTail s u) (qp : q.Prime) (qu : q∣u) :
    let e := u.factorization q
    ∃ v : ℕ, u=q^e*v ∧ ¬q∣v ∧ BadTail (s*q^e) v := by
  obtain ⟨up,cop,shape,absent⟩ := bad
  let e := u.factorization q
  let v := ordCompl[q] u
  have vp := Nat.ordCompl_pos q up.ne'
  have fresh := Nat.not_dvd_ordCompl qp up.ne'
  have fact : q^e*v=u := Nat.ordProj_mul_ordCompl_eq_self _ _
  have ep := qp.factorization_pos_of_dvd up.ne' qu
  have len := shape q (Nat.mem_primeFactors.mpr ⟨qp,qu,up.ne'⟩)
  have dvd : v∣u := fact ▸ dvd_mul_left _ _
  refine ⟨v,fact.symm,fresh,vp,Nat.coprime_mul_iff_left.mpr ⟨cop.coprime_dvd_right dvd,
    (qp.coprime_iff_not_dvd.mpr fresh).pow_left e⟩,
    (component_shape qp ep vp fresh len).mp ((congrArg PureThreeLengths fact).mpr shape),?_⟩
  rintro ⟨x,y,xy,hxy,pure,perfect⟩
  have xd : x∣v := xy ▸ dvd_mul_right _ _
  have yd : y∣v := xy ▸ dvd_mul_left _ _
  have xp : 0<x := (Nat.pos_of_mul_pos_left perfect.2)
  have xc := component_shape qp ep xp (fun hx => fresh (hx.trans xd)) len
  apply absent
  refine ⟨q^e*x,y,?_,Nat.coprime_mul_iff_left.mpr ⟨?_,hxy⟩,xc.mpr pure,?_⟩
  · calc u=q^e*v := fact.symm
         _=(q^e*x)*y := by rw [xy,Nat.mul_assoc]
  · exact (qp.coprime_iff_not_dvd.mpr (fun hy => fresh (hy.trans yd))).pow_left e
  · simpa only [Nat.mul_assoc] using perfect

private theorem split_value {q e a : ℕ} (qp : q.Prime) (split : q%3=1) (len : e+1=3^a) :
    (sigma 1 (q^e)).factorization 3=a := by
  rw [sigma_factorization_of_dvd_pred Nat.prime_three (by decide) qp (by omega),len,
    Nat.prime_three.factorization_pow,Finsupp.single_eq_same]

private theorem value_cap {x y r : ℕ} (pr : r.Prime) (xp : 0<x) (yp : 0<y)
    (cg : x≡y [MOD r^(x.factorization r+1)]) : y.factorization r≤x.factorization r := by
  by_contra! large
  have div := (pr.pow_dvd_iff_le_factorization yp.ne').mpr large
  have wrong := (cg.dvd_iff dvd_rfl).mpr div
  have bad := (pr.pow_dvd_iff_le_factorization xp.ne').mp wrong
  omega

private theorem inert_cap {s u q : ℕ} (sp : 0<s) (qp : q.Prime) (inert : q%3=2)
    (bad : BadTail s u) (cg : sigma 1 (s*u)≡2*(s*u) [MOD q^((sigma 1 s).factorization q+1)]) :
    u.factorization q≤(sigma 1 s).factorization q := by
  obtain ⟨up,cop,pure,_⟩ := bad
  have su := sigma_pos 1 u up.ne'
  have ss := sigma_pos 1 s sp.ne'
  have eq : (sigma 1 (s*u)).factorization q=(sigma 1 s).factorization q := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,Nat.factorization_mul ss.ne' su.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (inert_not_dvd_sigma_tail up pure qp inert),add_zero]
  rw [←eq] at cg
  have cap := value_cap qp (sigma_pos 1 _ (Nat.mul_pos sp up).ne')
    (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos sp up)) cg
  rw [eq] at cap
  apply le_trans _ cap
  exact (Nat.factorization_le_iff_dvd up.ne' (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos sp up)).ne').mpr
    ((dvd_mul_left u s).trans (dvd_mul_left (s*u) 2)) q

private def Front (s : ℕ) (T : Finset ℕ) :=
  ∀ r : ℕ, r.Prime → r%3=2 → r∣sigma 1 s → r∈T

private theorem advance_front {s q e : ℕ} {T : Finset ℕ} (front : Front s T) (qp : q.Prime)
    (cop : s.Coprime q) (len : ∃a : ℕ, e+1=3^a) : Front (s*q^e) T := by
  intro r pr rm div
  rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e)] at div
  rcases pr.dvd_mul.mp div with old|new
  · exact front r pr rm old
  · obtain ⟨a,el⟩ := len
    rw [sigma_one_apply_prime_pow qp,el] at new
    exact False.elim (inert_not_dvd_geometricBlock_three_pow pr rm q a new)

private theorem pay {T : Finset ℕ} {q e a v : ℕ} (qp : q.Prime) (ep : 0<e)
    (vp : 0<v) (fresh : ¬q∣v) (len : e+1=3^a) (choice : q∈T ∨ q%3=1) :
    budget T v < budget T (q^e*v) ∧
      (q%3=1 → e≤3^(budget T (q^e*v))) := by
  have sig := sigma_pos 1 _ (pow_ne_zero e qp.ne_zero)
  have vf := Nat.factorization_mul sig.ne' (sigma_pos 1 _ vp.ne').ne'
  have vm : q∉v.primeFactors := fun h => fresh (Nat.dvd_of_mem_primeFactors h)
  have inter : (insert q v.primeFactors∩T) = if q∈T then insert q (v.primeFactors∩T) else v.primeFactors∩T := by
    by_cases h : q∈T <;> ext p <;> simp [h]
  unfold budget
  rw [component_support qp ep vp,inter,isMultiplicative_sigma.map_mul_of_coprime
    ((qp.coprime_iff_not_dvd.mpr fresh).pow_left e),vf,Finsupp.add_apply]
  have na : q∉v.primeFactors∩T := fun h => vm (mem_inter.mp h).1
  have ap : 0<a := by
    cases a with
    | zero => simp at len; omega
    | succ a => omega
  constructor
  · by_cases qt : q∈T
    · rw [ite_eq_left qt,card_insert_of_notMem na]; omega
    · rw [ite_eq_right qt,split_value qp (choice.resolve_left qt) len]; omega
  · intro split
    rw [split_value qp split len]
    have b : a≤(if q∈T then insert q (v.primeFactors∩T) else v.primeFactors∩T).card +
        (a+(sigma 1 v).factorization 3) := by omega
    exact (by omega : e≤3^a).trans (Nat.pow_le_pow_right (by decide) b)

private theorem sample_step {s k : ℕ} {T : Finset ℕ} (hs : 1<s) (three : 3∣s)
    (front : Front s T) (samples : ∀m : ℕ, 0<m → Sample s T k m) :
    0<k ∧ ∃s' : ℕ, 1<s' ∧ 3∣s' ∧ Front s' T ∧ ∀m : ℕ, 0<m → Sample s' T (k-1) m := by
  classical
  have sig := sigma_pos 1 s (by omega)
  obtain ⟨u,initial,_,cg⟩ := samples (sigma 1 s) sig
  have nonperfect : ¬s.Perfect := by
    intro pp
    apply initial.2.2.2
    exact ⟨1,u,by simp,by simp,by simp [PureThreeLengths],by simpa using pp⟩
  obtain ⟨q,qm,force⟩ := SquareTail.forcing_prime hs nonperfect
  have qp := Nat.prime_of_mem_primeFactors qm
  have qc : s.Coprime q := initial.2.1.coprime_dvd_right (force u initial.2.1 initial.1 cg)
  have q3 : q≠3 := by rintro rfl; exact (Nat.prime_three.coprime_iff_not_dvd.mp qc.symm) three
  have n3 : ¬3∣q := fun d => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d).symm
  have chooseq : q∈T ∨ q%3=1 := by
    by_cases split : q%3=1
    · exact Or.inr split
    · exact Or.inl (front q qp (by omega) (Nat.dvd_of_mem_primeFactors qm))
  let B := q^((sigma 1 s).factorization q+1)
  let K := max ((sigma 1 s).factorization q) (3^k)
  let D := range (K+1)
  let P (e m : ℕ) := 0<k ∧ 0<e ∧ (∃a : ℕ,e+1=3^a) ∧ Sample (s*q^e) T (k-1) m
  have restrict (e m n : ℕ) (dv : m∣n) (h : P e n) : P e m :=
    ⟨h.1,h.2.1,h.2.2.1,lower_mod dv h.2.2.2⟩
  have accepts (m : ℕ) (mp : 0<m) : ∃e∈D,P e m := by
    have bp : 0<B := pow_pos qp.pos _
    obtain ⟨U,bu,cap,g⟩ := samples ((sigma 1 s*B)*m) (Nat.mul_pos (Nat.mul_pos sig bp) mp)
    have sm : sigma 1 s∣(sigma 1 s*B)*m := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    have bm : B∣(sigma 1 s*B)*m := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    have qu := force U bu.2.1 bu.1 (g.of_dvd sm)
    let e := U.factorization q
    have ep : 0<e := qp.factorization_pos_of_dvd bu.1.ne' qu
    obtain ⟨a,el⟩ := bu.2.2.1 q (Nat.mem_primeFactors.mpr ⟨qp,qu,bu.1.ne'⟩)
    obtain ⟨v,fact,fresh,bv⟩ := remove_component bu qp qu
    have charge := pay (T:=T) qp ep bv.1 fresh el chooseq
    change U=q^e*v at fact
    change budget T v<budget T (q^e*v) ∧ (q%3=1 → e≤3^(budget T (q^e*v))) at charge
    rw [←fact] at charge
    have small : e≤K := by
      by_cases split : q%3=1
      · exact ((charge.2 split).trans (Nat.pow_le_pow_right (by decide) cap)).trans (le_max_right _ _)
      · exact (inert_cap (by omega) qp (by omega) bu (g.of_dvd bm)).trans (le_max_left _ _)
    have val := charge.1
    refine ⟨e,mem_range.mpr (by omega),by omega,ep,⟨a,el⟩,v,bv,by omega,?_⟩
    simpa only [Nat.mul_assoc,←fact] using g.of_dvd (dvd_mul_left m (sigma 1 s*B))
  obtain ⟨e,_,persist⟩ := persistent_choice D P restrict accepts
  obtain ⟨kp,ep,el,_⟩ := persist 1 (by decide)
  exact ⟨kp,s*q^e,one_lt_mul_of_lt_of_le hs (Nat.one_le_pow _ _ qp.pos),
    three.trans (dvd_mul_right _ _),advance_front front qp qc el,fun m mp => (persist m mp).2.2.2⟩

private theorem no_samples (k : ℕ) (T : Finset ℕ) :
    ∀ s : ℕ, 1<s → 3∣s → Front s T → ¬∀m : ℕ, 0<m → Sample s T k m := by
  induction k with
  | zero =>
    intro s hs three front h
    exact Nat.not_lt_zero _ (sample_step hs three front h).1
  | succ k ih =>
    intro s hs three front h
    obtain ⟨_,s',sp',thr',front',h'⟩ := sample_step hs three front h
    exact ih s' sp' thr' front' h'

private theorem initial_sigma_cap {s u : ℕ} (sp : 0<s) (three : 3∣s) (up : 0<u) (cop : s.Coprime u)
    (cg : sigma 1 (s*u) ≡ 2*(s*u) [MOD 3^((2*s).factorization 3+1)]) :
    (sigma 1 u).factorization 3 ≤ (2*s).factorization 3 := by
  have no := Nat.prime_three.coprime_iff_not_dvd.mp (cop.coprime_dvd_left three)
  have rp : 0<2*s := Nat.mul_pos (by decide) sp
  have right : (2*(s*u)).factorization 3=(2*s).factorization 3 := by
    rw [←Nat.mul_assoc,Nat.factorization_mul rp.ne' up.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no,add_zero]
  rw [←right] at cg
  have upper := value_cap Nat.prime_three (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos sp up))
    (sigma_pos 1 _ (Nat.mul_pos sp up).ne') cg.symm
  rw [right,isMultiplicative_sigma.map_mul_of_coprime cop,Nat.factorization_mul
    (sigma_pos 1 _ sp.ne').ne' (sigma_pos 1 _ up.ne').ne',Finsupp.add_apply] at upper
  omega

/-- For a fixed core divisible by three, one modulus forces an actual perfect
completion on a unitary subproduct of any passing tail. No cardinality,
prime-size, or exponent bounds on the tail are assumed. -/
theorem exists_modulus_forcing_perfect_length_subtail {C : ℕ} (hc : 1<C) (three : 3∣C) :
    ∃ M : ℕ, 0<M ∧ ∀ u : ℕ, 0<u → C.Coprime u → PureThreeLengths u →
      sigma 1 (C*u) ≡ 2*(C*u) [MOD M] → HasPerfectLengthSubtail C u := by
  classical
  let T := (sigma 1 C).primeFactors
  let j := (2*C).factorization 3
  let d := 3^(j+1)
  have sig := sigma_pos 1 C (by omega)
  by_contra! locally
  apply no_samples (T.card+j) T C hc three (fun r pr _ dv => Nat.mem_primeFactors.mpr ⟨pr,dv,sig.ne'⟩)
  intro m mp
  obtain ⟨u,up,cop,pure,cg,absent⟩ := locally (d*m) (Nat.mul_pos (pow_pos (by decide) _) mp)
  have cap := initial_sigma_cap (by omega) three up cop (cg.of_dvd (dvd_mul_right d m))
  exact ⟨u,⟨up,cop,pure,absent⟩,Nat.add_le_add (card_le_card inter_subset_right) cap,
    cg.of_dvd (dvd_mul_left m d)⟩

/-- Local solvability in odd pure-length tails at every modulus is equivalent
to an actual odd perfect completion of that same core. -/
theorem all_moduli_iff_odd_perfect_length_completion {C : ℕ} (hc : 1<C) (three : 3∣C) :
    (∀ M : ℕ, 0<M → ∃ u : ℕ, 0<u ∧ C.Coprime u ∧ PureThreeLengths u ∧ Odd (C*u) ∧
      sigma 1 (C*u) ≡ 2*(C*u) [MOD M]) ↔
      ∃ v : ℕ, 0<v ∧ C.Coprime v ∧ PureThreeLengths v ∧ Odd (C*v) ∧ (C*v).Perfect := by
  constructor
  · intro locally
    obtain ⟨M,mp,ok⟩ := exists_modulus_forcing_perfect_length_subtail hc three
    obtain ⟨u,up,cop,pure,odd,cg⟩ := locally M mp
    obtain ⟨v,w,fact,_,pv,perf⟩ := ok u up cop pure cg
    have dv : v∣u := fact ▸ dvd_mul_right _ _
    exact ⟨v,Nat.pos_of_mul_pos_left perf.2,cop.coprime_dvd_right dv,pv,
      Odd.of_dvd_nat odd (Nat.mul_dvd_mul_left C dv),perf⟩
  · rintro ⟨v,vp,cop,pv,odd,perf⟩ M _
    refine ⟨v,vp,cop,pv,odd,?_⟩
    rw [sigma_one_apply,(Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf]

/-- One positive modulus rules out every odd local candidate when the core
has no odd perfect completion with pure three-power lengths. -/
theorem exists_modulus_excluding_odd_length_tails {C : ℕ} (hc : 1<C) (three : 3∣C)
    (no : ¬∃v : ℕ, 0<v ∧ C.Coprime v ∧ PureThreeLengths v ∧ Odd (C*v) ∧ (C*v).Perfect) :
    ∃ M : ℕ, 0<M ∧ ∀u : ℕ, 0<u → C.Coprime u → PureThreeLengths u → Odd (C*u) →
      ¬sigma 1 (C*u) ≡ 2*(C*u) [MOD M] := by
  classical
  by_contra! locally
  exact no ((all_moduli_iff_odd_perfect_length_completion hc three).mp locally)

end OddPerfect.LengthRemainder

#print axioms OddPerfect.LengthRemainder.exists_modulus_forcing_perfect_length_subtail
#print axioms OddPerfect.LengthRemainder.all_moduli_iff_odd_perfect_length_completion
#print axioms OddPerfect.LengthRemainder.exists_modulus_excluding_odd_length_tails
