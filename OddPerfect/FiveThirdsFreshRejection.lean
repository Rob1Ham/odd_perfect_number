module

public import OddPerfect.FiveThirdsSplitNear
public import OddPerfect.PerfectLengthRemainder
import all OddPerfect.PerfectLengthRemainder
import all OddPerfect.FiveThirdsSquareTailControl

/-!
# A fresh prime-square obstruction for locally admissible exact-five cores

BRANCH_MAP: ROOT. Refute a uniform bound on the moduli needed to reject
uncompletable exact-five cores, even for local witnesses near 5/3 with maximal
split count. An inert prime divides the core divisor sum precisely once.
Every coprime tail of pure three-power lengths preserves that valuation.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset OddPerfect.LengthRemainder

@[expose] def splitCore (e p f : ℕ) := 5*(3^e*p^f)

private theorem valuation_one {u r : ℕ} (pr : r.Prime) (u0 : u≠0) (dv : r∣u)
    (no : ¬r^2∣u) : u.factorization r=1 := by
  have := pr.factorization_pos_of_dvd u0 dv
  have : ¬2≤u.factorization r := fun h => no ((pr.pow_dvd_iff_le_factorization u0).mpr h)
  omega

/-- The core divisor sum has exactly one factor of the marker and its doubled
core is a unit at that prime. -/
theorem SplitRejectionPrime.coreValuation {M B e p f k r : ℕ} {S : Finset ℕ}
    (m : SplitRejectionPrime M B e p k r) (s : MaximalSplitSeed M B e p f k S) :
    (sigma 1 (splitCore e p f)).factorization r=1 ∧ ¬r∣2*splitCore e p f := by
  have hp := s.supplierPrime
  have pbig := s.supplierLarge
  have rb : 6<r := by have := (le_max_left _ _).trans_lt m.large; omega
  have r6 := Nat.not_dvd_of_pos_of_lt (by decide : 0<6) rb
  have r2 := Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<r)
  have r3 := Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<r)
  have r5 := Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<r)
  have dr2 : r∣r^2 := dvd_pow_self r (by decide)
  have rp : ¬r∣p := fun h => m.prime.not_dvd_one ((m.supplierResidue.dvd_iff dr2).mp h)
  have free : ¬r∣2*splitCore e p f := by
    simp only [splitCore,m.prime.dvd_mul]
    exact fun h => h.elim r2 (fun h' => h'.elim r5 (fun h'' =>
      h''.elim (fun d => r3 (m.prime.dvd_of_dvd_pow d)) (fun d => rp (m.prime.dvd_of_dvd_pow d))))
  refine ⟨?_,free⟩
  have c3 := ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_left e |>.pow_right f
  have c5 : Nat.Coprime 5 (3^e*p^f) :=
    ((by decide : Nat.Coprime 5 3).pow_right _).mul_right
      (((Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (by omega)).pow_right _)
  have sf : sigma 1 5=6 := by
    rw [show (5:ℕ)=5^1 by decide,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have rm : sigma 1 (p^f)≡5*k [MOD r^2] := s.lengthEq ▸ sigma_modEq_of_one hp m.supplierResidue f
  have sp := (sigma_pos 1 _ (pow_ne_zero f hp.ne_zero)).ne'
  have vp := valuation_one m.prime sp ((rm.dvd_iff dr2).mpr m.lengthDiv)
    (fun d => m.lengthSquareFree ((rm.dvd_iff dvd_rfl).mp d))
  have sa := sigma_pos 1 (3^e) (pow_ne_zero _ (by decide))
  have ra := Nat.not_dvd_of_pos_of_lt sa m.sigmaLarge
  rw [splitCore,isMultiplicative_sigma.map_mul_of_coprime c5,isMultiplicative_sigma.map_mul_of_coprime c3,sf,
    Nat.factorization_mul (by decide) (Nat.mul_ne_zero sa.ne' sp),Finsupp.add_apply,
    Nat.factorization_mul sa.ne' sp,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd r6,
    Nat.factorization_eq_zero_of_not_dvd ra,vp]
  decide

/-- The fresh modulus r² rejects every coprime tail of pure three-power lengths. -/
theorem SplitRejectionPrime.rejects {M B e p f k r U : ℕ} {S : Finset ℕ}
    (m : SplitRejectionPrime M B e p k r) (s : MaximalSplitSeed M B e p f k S)
    (up : 0<U) (cop : (splitCore e p f).Coprime U) (pure : PureThreeLengths U) :
    ¬sigma 1 (splitCore e p f * U) ≡ 2*(splitCore e p f * U) [MOD r^2] := by
  obtain ⟨single,unit⟩ := m.coreValuation s
  have ppos := s.supplierPrime.pos
  exact pure_three_rejects_of_single_inert (by unfold splitCore; positivity)
    m.prime m.inert unit single up cop pure

/-- The first power of the marker admits the genuine pure tail r². Thus the
second power is the first rejecting power of this marker. -/
theorem SplitRejectionPrime.accepts_first_power {M B e p f k r : ℕ} {S : Finset ℕ}
    (m : SplitRejectionPrime M B e p k r) (s : MaximalSplitSeed M B e p f k S) :
    0<r^2 ∧ (splitCore e p f).Coprime (r^2) ∧ PureThreeLengths (r^2) ∧
    sigma 1 (splitCore e p f*r^2) ≡ 2*(splitCore e p f*r^2) [MOD r] := by
  obtain ⟨sv,unit⟩ := m.coreValuation s
  have rn : ¬r∣splitCore e p f := fun h => unit (dvd_mul_of_dvd_right h 2)
  have cop := (m.prime.coprime_iff_not_dvd.mpr rn).symm.pow_right 2
  have pp := s.supplierPrime.pos
  have cp : 0<splitCore e p f := by unfold splitCore; positivity
  refine ⟨pow_pos m.prime.pos _,cop,?_,?_⟩
  · intro q h
    have qp := Nat.prime_of_mem_primeFactors h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq qp m.prime).mp (qp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h))
    exact ⟨1,by rw [Nat.factorization_pow_self qp]; decide⟩
  · have sdv := (m.prime.pow_dvd_iff_le_factorization (sigma_pos 1 _ cp.ne').ne' (k:=1)).mpr sv.ge
    rw [isMultiplicative_sigma.map_mul_of_coprime cop]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by simpa using sdv) _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_pow_self r (by decide : 2≠0)) _) 2)).symm

private theorem squareTail_pure {S U : Finset ℕ} (hp : ∀q∈S,q.Prime)
    (hq : ∀q∈U,q.Prime) (disj : ∀q∈S,q∉U) : PureThreeLengths (squareControlTail S*squareControlTail U) := by
  intro q h
  have vs := squareControl_factorization (u:=1) (by decide) hp (fun p m => (hp p m).not_dvd_one) q
  have vu := squareControl_factorization (u:=1) (by decide) hq (fun p m => (hq p m).not_dvd_one) q
  simp only [one_mul,Nat.factorization_one,Finsupp.zero_apply] at vs vu
  have val := (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd
    (Nat.mul_pos (squareControlTail_pos hp) (squareControlTail_pos hq)).ne' (Nat.dvd_of_mem_primeFactors h)
  refine ⟨1,?_⟩
  rw [Nat.factorization_mul (squareControlTail_pos hp).ne' (squareControlTail_pos hq).ne',
    Finsupp.add_apply,vs,vu] at val ⊢
  by_cases a : q∈S <;> by_cases b : q∈U <;> simp_all

/-- Every prescribed finite list and all positive moduli up to B admit the
same near-five-thirds square completion. A fresh prime square simultaneously
rejects every pure-three-length completion of precisely that core. -/
theorem five_thirds_fresh_rejection (D : Finset ℕ) (hD : ∀m∈D,0<m) (B : ℕ)
    {ε : ℚ} (hε : 0<ε) :
    let tests := D ∪ Icc 1 B
    let M := ∏ m∈tests,m
    ∃ (e p f k r : ℕ) (S U : Finset ℕ),
      MaximalSplitSeed M B e p f k S ∧ SplitRejectionPrime M B e p k r ∧
      MaximalSplitCompletion M B e p f S U ε ∧
      let C := splitCore e p f
      let t := squareControlTail S*squareControlTail U
      let d := 3^e*p^f*t
      0<t ∧ C.Coprime t ∧ PureThreeLengths t ∧
      (∀m∈tests,m<r ∧ sigma 1 (C*t) ≡ 2*(C*t) [MOD m]) ∧
      (squareSourcesOne d).card=e-1 ∧ 5/3-ε<d.abundancyIndex ∧ d.abundancyIndex<5/3 ∧
      (sigma 1 C).factorization r=1 ∧
      (sigma 1 (C*r^2) ≡ 2*(C*r^2) [MOD r]) ∧
      (∀v : ℕ, 0<v → C.Coprime v → PureThreeLengths v → ¬sigma 1 (C*v) ≡ 2*(C*v) [MOD r^2]) := by
  classical
  dsimp only
  let tests := D ∪ Icc 1 B
  let M := ∏ m∈tests,m
  have hpos (m : ℕ) (h : m∈tests) : 0<m := by
    rcases mem_union.mp h with h|h
    · exact hD m h
    · exact (mem_Icc.mp h).1
  have hm : 0<M := prod_pos hpos
  obtain ⟨e,p,f,k,r,S,s,m⟩ := exists_maximal_split_seed_with_rejection M B hm
  obtain ⟨U,w⟩ := s.exists_completion hm hε
  refine ⟨e,p,f,k,r,S,U,s,m,w,?_⟩
  let base := 3^e*p^f
  let t := squareControlTail S*squareControlTail U
  let d := base*t
  have prS (q : ℕ) (h : q∈S) := (s.split q h).1
  obtain ⟨uprops,_,_,no5,_,_,_,_,num,_,bal,_,_,near,under⟩ := w
  have prU (q : ℕ) (h : q∈U) := (uprops q h).1
  have ps := squareControlTail_pos prS
  have pu := squareControlTail_pos prU
  have bp := s.supplierPrime.pos
  have basep : 0<base := Nat.mul_pos (by positivity) (pow_pos bp _)
  have corecop {q : ℕ} (pr : q.Prime) (big : B+5<q) (large : base<q) : ¬q∣splitCore e p f := by
    exact fun h => (pr.dvd_mul.mp h).elim (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      (Nat.not_dvd_of_pos_of_lt basep large)
  have copS := squareControl_coprime prS (fun q h => corecop (prS q h)
    ((le_max_left _ _).trans_lt (s.split q h).2.1) ((le_max_right _ _).trans_lt (s.split q h).2.1))
  have copU := squareControl_coprime prU (fun q h => corecop (prU q h)
    ((le_max_left _ _).trans_lt (uprops q h).2.2.2)
    ((Nat.le_mul_of_pos_right base ps).trans_lt ((le_max_right _ _).trans_lt (uprops q h).2.2.2)))
  have disj (q : ℕ) (hs : q∈S) : q∉U := by
    intro hu
    have sm := (s.split q hs).2.2.of_dvd (dvd_mul_right 3 _)
    have um := (uprops q hu).2.1
    change q%3=1 at sm
    omega
  have dEq : base*squareControlTail S*squareControlTail U = d := Nat.mul_assoc ..
  change ¬5∣base*squareControlTail S*squareControlTail U at no5
  rw [dEq] at no5
  change (squareSourcesOne (base*squareControlTail S*squareControlTail U)).card=_ at num
  rw [dEq] at num
  change 5/3-ε<(base*squareControlTail S*squareControlTail U).abundancyIndex at near
  change (base*squareControlTail S*squareControlTail U).abundancyIndex<5/3 at under
  rw [dEq] at near under
  change 3*sigma 1 (base*squareControlTail S*squareControlTail U)≡5*(base*squareControlTail S*squareControlTail U) [MOD _] at bal
  rw [dEq] at bal
  refine ⟨Nat.mul_pos ps pu,copS.mul_right copU,squareTail_pure prS prU disj,?_,num,near,under,
    (m.coreValuation s).1,(m.accepts_first_power s).2.2.2,fun _ hv cop pure => m.rejects s hv cop pure⟩
  intro a ha
  have dvdM : a∣M := dvd_prod_of_mem id ha
  have am : a∣(150*M)*3^(e+1) := (dvdM.trans (dvd_mul_left M 150)).trans (dvd_mul_right _ _)
  refine ⟨(Nat.le_of_dvd (show 0<(150*M)*3^(e+1) by positivity) am).trans_lt ((le_max_right _ _).trans_lt m.large),?_⟩
  have cop5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr no5
  have eq : splitCore e p f*t=5*d := Nat.mul_assoc 5 base t
  change sigma 1 (splitCore e p f*t) ≡ 2*(splitCore e p f*t) [MOD a]
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime cop5]
  have s5 : sigma 1 5=6 := by
    rw [show (5:ℕ)=5^1 by decide,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  rw [s5]
  simpa only [←Nat.mul_assoc] using (bal.of_dvd am).mul_left 2

/-- No absolute positive modulus cutoff suffices to identify uncompletable
cores. One positive, odd, pure-length candidate passes every test up to B. -/
theorem no_uniform_pure_three_rejection_cutoff (B : ℕ) :
    ∃ C t : ℕ, 0<C ∧ 3∣C ∧ Odd C ∧ 0<t ∧ C.Coprime t ∧ PureThreeLengths t ∧ Odd (C*t) ∧
      (∀a : ℕ, 0<a → a≤B → sigma 1 (C*t) ≡ 2*(C*t) [MOD a]) ∧
      (∀v : ℕ, 0<v → C.Coprime v → PureThreeLengths v → ¬(C*v).Perfect) := by
  obtain ⟨e,p,f,k,r,S,U,s,_,w,up,cop,pure,test,_,_,_,_,_,reject⟩ :=
    five_thirds_fresh_rejection ∅ (by simp) B (ε:=1) (by decide)
  let C := splitCore e p f
  let t := squareControlTail S*squareControlTail U
  have pp := s.supplierPrime
  have pb := s.supplierLarge
  have eh := s.threeHigh
  have oddC : Odd C := (by decide : Odd 5).mul ((by decide : Odd 3).pow.mul ((pp.odd_of_ne_two (by omega)).pow))
  have cpos : 0<C := by have := pp.pos; dsimp [C,splitCore]; positivity
  have three : 3∣C := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : e≠0)) _) _
  obtain ⟨_,od,_⟩ := w
  have full : Odd (C*t) := by
    change Odd (5*(3^e*p^f)*(squareControlTail S*squareControlTail U))
    simpa only [Nat.mul_assoc] using (by decide : Odd 5).mul od
  refine ⟨C,t,cpos,three,oddC,up,cop,pure,full,?_,?_⟩
  · intro a ha hb
    exact (test a (mem_union.mpr (Or.inr (mem_Icc.mpr ⟨ha,hb⟩)))).2
  · intro v vp cv pv perf
    have eq : sigma 1 (C*v)=2*(C*v) := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos cpos vp)).mp perf
    exact reject v vp cv pv (eq ▸ Nat.ModEq.refl _)

end OddPerfect.FiveThirds
