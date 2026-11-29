module

public import OddPerfect.PerfectLengthRemainder
import all OddPerfect.PerfectLengthRemainder
import OddPerfect.FiveThirdsInertAscent
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Fourth powers preserving a core's local data

BRANCH_MAP: ROOT. Closure argument: refute certification of existence from
any finite collection of core signatures, while retaining the original core
and all its exponents. The enlarged core has a prime-power modulus excluding
all coprime tails with three-power component lengths.
-/

public section
namespace OddPerfect.NeutralQuartic
open ArithmeticFunction Finset
open LengthRemainder

private abbrev block (a : ℕ) := 1+a+a^2+a^3+a^4

private theorem block_congr {a b m : ℕ} (h : a≡b [MOD m]) : block a ≡ block b [MOD m] :=
  (((h.add_left 1).add (h.pow 2)).add (h.pow 3)).add (h.pow 4)

private theorem block_sum {p : ℕ} (hp : p.Prime) : sigma 1 (p^4)=block p := by
  rw [sigma_one_apply_prime_pow hp]
  simp [block,sum_range_succ]

private theorem value_eq {x y r : ℕ} (hp : r.Prime) (hx : 0<x) (hy : 0<y)
    (cg : x ≡ y [MOD r^(x.factorization r+1)]) : y.factorization r=x.factorization r := by
  apply le_antisymm
  · by_contra! lt
    exact Nat.pow_succ_factorization_not_dvd hx.ne' hp
      ((cg.dvd_iff dvd_rfl).mpr ((hp.pow_dvd_iff_le_factorization hy.ne').mpr lt))
  · exact (hp.pow_dvd_iff_le_factorization hy.ne').mp
      ((cg.dvd_iff (pow_dvd_pow r (by omega))).mp ((hp.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl))

private theorem witness_factor {F : ℕ} (hF : 0<F) :
    ∃ a r : ℕ, r.Prime ∧ r%3=2 ∧ ¬r∣F ∧ ¬r∣a ∧ Odd ((block a).factorization r) := by
  let s := ordCompl[3] F
  let a := s^2
  have cop : ¬3∣s := Nat.not_dvd_ordCompl Nat.prime_three hF.ne'
  have sr : s%3=1 ∨ s%3=2 := by omega
  have eq : a≡1 [MOD 3] := by
    rcases sr with h | h
    · exact ((show s≡1 [MOD 3] from h).pow 2).trans (by decide)
    · exact ((show s≡2 [MOD 3] from h).pow 2).trans (by decide)
  have bm : (block a)%3=2 := (block_congr eq).trans (by decide : block 1 ≡ 2 [MOD 3])
  obtain ⟨r,mem,ir,od⟩ := FiveThirds.exists_inert_odd_factor bm
  have pr := Nat.prime_of_mem_primeFactors mem
  have div := Nat.dvd_of_mem_primeFactors mem
  have no : ¬r∣a := by
    intro ra
    have ba := block_congr (Nat.modEq_zero_iff_dvd.mpr ra)
    have bad : r∣1 := by simpa [block] using (ba.dvd_iff dvd_rfl).mp div
    exact pr.not_dvd_one bad
  refine ⟨a,r,pr,ir,?_,no,od⟩
  intro rf
  have notThree : ¬3∣r := fun d => by
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d
    omega
  exact no ((Nat.dvd_ordCompl_of_dvd_not_dvd rf notThree).trans (dvd_pow_self s (by decide : 2≠0)))

/-- Moving a fifth-block root within its residue class gives a root of exact
valuation one at every prime different from five. -/
private theorem simple_lift {a r : ℕ} (pr : r.Prime) (nfive : ¬r∣5) (hit : r∣block a)
    (na : ¬r∣a) : ∃ b, ¬r∣b ∧ (block b).factorization r=1 := by
  have val {x : ℕ} (d : r∣block x) (nd : ¬r^2∣block x) : (block x).factorization r=1 := by
    have pos : 0<block x := by dsimp [block]; positivity
    have lo := pr.factorization_pos_of_dvd pos.ne' d
    have hi : ¬2≤(block x).factorization r := fun h => nd ((pr.pow_dvd_iff_le_factorization pos.ne').mpr h)
    omega
  by_cases high : r^2∣block a
  · let b := a*(1+r)
    have bm : b≡a [MOD r] := by
      dsimp [b]
      simpa using (((Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)).add_left 1).mul_left a)
    have bn : ¬r∣b := fun d => na ((bm.dvd_iff dvd_rfl).mp d)
    refine ⟨b,bn,val (((block_congr bm).dvd_iff dvd_rfl).mpr hit) ?_⟩
    intro bad
    let X := (r : ZMod (r^2))
    have x2 : X^2=0 := by
      exact (Nat.cast_pow r 2).symm.trans ((ZMod.natCast_eq_zero_iff (r^2) (r^2)).mpr dvd_rfl)
    have one {t : ℕ} (dv : r^2∣block t) : (t : ZMod (r^2))^5=1 := by
      have z := (ZMod.natCast_eq_zero_iff (block t) (r^2)).mpr dv
      simp only [block,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at z
      linear_combination ((t : ZMod (r^2))-1)*z
    have zz := one bad
    simp only [b,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at zz
    change ((a:ZMod (r^2))*(1+X))^5=1 at zz
    rw [mul_pow,one high,one_mul] at zz
    have ex : (1+X)^5=1+5*X := by
      calc
        _ = 1+5*X+X^2*(10+10*X+5*X^2+X^3) := by ring
        _ = _ := by rw [x2]; ring
    rw [ex] at zz
    have z : 5*X=0 := by linear_combination zz
    have d : r^2∣5*r := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [X] using z)
    rw [pow_two] at d
    exact nfive (Nat.dvd_of_mul_dvd_mul_right pr.pos d)
  · exact ⟨a,na,val hit high⟩

private theorem prime_in_two_classes {M R a : ℕ} (mp : 0<M) (rp : 0<R)
    (co : M.Coprime R) (ca : a.Coprime R) (B : ℕ) :
    ∃ p>B, p.Prime ∧ p ≡ M-1 [MOD M] ∧ p ≡ a [MOD R] := by
  let v := Nat.chineseRemainder co (M-1) a
  have cm : (v:ℕ).Coprime M := by
    change (v:ℕ).gcd M=1
    rw [v.prop.1.gcd_eq]
    exact (Nat.coprime_self_sub_left mp).mpr (by simp)
  have cr : (v:ℕ).Coprime R := by
    change (v:ℕ).gcd R=1
    rw [v.prop.2.gcd_eq]
    exact ca
  obtain ⟨p,large,pp,mod⟩ := Nat.forall_exists_prime_gt_and_modEq B (Nat.mul_pos mp rp).ne'
    (cm.mul_right cr)
  exact ⟨p,large,pp,(mod.of_dvd (dvd_mul_right M R)).trans v.prop.1,
    (mod.of_dvd (dvd_mul_left R M)).trans v.prop.2⟩

private theorem neutral_pair {p M : ℕ} (mp : 0<M) (pp : p.Prime) (eq : p≡M-1 [MOD M]) :
    p^4≡1 [MOD M] ∧ sigma 1 (p^4)≡1 [MOD M] := by
  have z := (ZMod.natCast_eq_natCast_iff p (M-1) M).mpr eq
  have mz : (p:ZMod M) = -1 := by
    simpa [Nat.cast_sub (show 1≤M from mp)] using z
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    norm_num [mz]
  · rw [block_sum pp]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    norm_num [block,mz]

/-- Adjoin one arbitrarily large prime fourth power. The core and its divisor
sum keep their prescribed residues. A different prime-power modulus excludes
every coprime completion with three-power component lengths. -/
theorem exists_neutral_quartic_rejecting {C M : ℕ} (cp : 0<C) (mp : 0<M) (B : ℕ) :
    ∃ p r : ℕ, p.Prime ∧ max 2 (max B C)<p ∧ r.Prime ∧ r%3=2 ∧ B<r ∧ ¬r∣M ∧
      C*p^4 ≡ C [MOD M] ∧ sigma 1 (C*p^4) ≡ sigma 1 C [MOD M] ∧
      ∀ D : ℕ, 0<D → D ≡ C*p^4 [MOD r^2] →
        sigma 1 D ≡ sigma 1 (C*p^4) [MOD r^2] →
        ∀ U : ℕ, 0<U → D.Coprime U → PureThreeLengths U →
          ¬sigma 1 (D*U) ≡ 2*(D*U) [MOD r^2] := by
  have cs := sigma_pos 1 C cp.ne'
  let F := 2*M*C*sigma 1 C
  have fpos : 0<F := by dsimp [F]; positivity
  let G := (F*5)*Nat.factorial B
  have gp : 0<G := Nat.mul_pos (Nat.mul_pos fpos (by decide)) (Nat.factorial_pos B)
  obtain ⟨x,r,pr,ir,nG,nx,ox⟩ := witness_factor gp
  have nF : ¬r∣F := fun d => nG ((d.trans (dvd_mul_right F 5)).trans (dvd_mul_right _ _))
  have nfive : ¬r∣5 := fun d => nG ((d.trans (dvd_mul_left 5 F)).trans (dvd_mul_right _ _))
  have rlarge : B<r := by
    by_contra! small
    exact nG ((Nat.dvd_factorial pr.pos small).trans (dvd_mul_left _ _))
  have hit : r∣block x := by
    by_contra nd
    rw [Nat.factorization_eq_zero_of_not_dvd nd] at ox
    exact (by decide : ¬Odd 0) ox
  obtain ⟨a,na,aval⟩ := simple_lift pr nfive hit nx
  have n2 : ¬r∣2 := fun d => nF (((dvd_mul_of_dvd_left d M).trans (dvd_mul_right _ C)).trans (dvd_mul_right _ _))
  have nm : ¬r∣M := fun d => nF (((dvd_mul_of_dvd_right d 2).trans (dvd_mul_right _ C)).trans (dvd_mul_right _ _))
  have nc : ¬r∣C := fun d => nF ((dvd_mul_of_dvd_right d (2*M)).trans (dvd_mul_right _ _))
  have ns : ¬r∣sigma 1 C := fun d => nF (dvd_mul_of_dvd_right d _)
  let R := r^2
  have mpR : M.Coprime R := (pr.coprime_iff_not_dvd.mpr nm).symm.pow_right _
  have apR : a.Coprime R := (pr.coprime_iff_not_dvd.mpr na).symm.pow_right _
  obtain ⟨p,big,pp,pm,pa⟩ := prime_in_two_classes mp (pow_pos pr.pos _) mpR apR (max r (max 2 (max B C)))
  have bnd := (le_max_right _ _).trans_lt big
  have np : ¬r∣p := fun d => (ne_of_lt ((le_max_left _ _).trans_lt big)) ((Nat.prime_dvd_prime_iff_eq pr pp).mp d)
  have Cp : C.Coprime p := (pp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt cp ((le_max_right B C).trans_lt ((le_max_right _ _).trans_lt bnd)))).symm
  have Cpow := Cp.pow_right 4
  have mult : sigma 1 (C*p^4) = sigma 1 C * sigma 1 (p^4) := isMultiplicative_sigma.map_mul_of_coprime Cpow
  obtain ⟨pn,sn⟩ := neutral_pair mp pp pm
  have sv := sigma_pos 1 (p^4) (pow_ne_zero _ pp.ne_zero)
  have jval : (sigma 1 (p^4)).factorization r=1 := by
    rw [block_sum pp,←aval]
    apply value_eq pr (by dsimp [block]; positivity) (by dsimp [block]; positivity)
    rw [aval]
    exact block_congr pa.symm
  refine ⟨p,r,pp,bnd,pr,ir,rlarge,nm,by simpa using pn.mul_left C,?_,?_⟩
  · rw [mult]
    simpa using sn.mul_left (sigma 1 C)
  · intro D dp dm ds U up co sh eq
    have corepos := Nat.mul_pos cp (pow_pos pp.pos 4)
    have coreval : (sigma 1 (C*p^4)).factorization r=1 := by
      rw [mult,Nat.factorization_mul cs.ne' sv.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd ns,jval,zero_add]
    have Dval : (sigma 1 D).factorization r=1 := by
      refine Eq.trans (value_eq pr (sigma_pos 1 _ corepos.ne') (sigma_pos 1 _ dp.ne') ?_) coreval
      rw [coreval]
      exact ds.symm
    have Dunit : ¬r∣D := fun h => ((pr.dvd_mul.mp ((dm.dvd_iff (dvd_pow_self r
      (by decide : 2≠0))).mp h)).elim nc (fun v => np (pr.dvd_of_dvd_pow v)))
    exact pure_three_rejects_of_single_inert dp pr ir
      (fun h => (pr.dvd_mul.mp h).elim n2 Dunit) Dval up co sh eq

end OddPerfect.NeutralQuartic

#print axioms OddPerfect.NeutralQuartic.exists_neutral_quartic_rejecting
