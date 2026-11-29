module

public import OddPerfect.FiveThirdsSplitSeed
public import OddPerfect.CountClasses
import all OddPerfect.FiveThirdsNearIndex
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Near-five-thirds squares with maximal ordinary split-square supply at three

BRANCH_MAP: ROOT. Closure argument: Refute a uniform positive index gap even
when all but one of the required copies of three come from ordinary split
squares, the supplier length is coprime to three, and every prescribed finite
balance congruence holds.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

private theorem odd_square_tail {S : Finset ℕ} (pr : ∀ q∈S,q.Prime) (lo : ∀ q∈S,2<q) :
    Odd (squareControlTail S) ∧ IsSquare (squareControlTail S) := by
  constructor
  · apply Nat.coprime_two_left.mp (Nat.coprime_prod_right_iff.mpr ?_)
    intro q hq
    exact ((pr q hq).odd_of_ne_two (ne_of_gt (lo q hq))).coprime_two_left.pow_right _
  · rw [squareControlTail,prod_pow]
    exact (by decide : Even 2).isSquare_pow _

/-- Properties of the same local square-tail witness, including its index,
split count, and the valuations at three and five. -/
@[expose] def MaximalSplitCompletion (M B e p f : ℕ) (S U : Finset ℕ) (ε : ℚ) : Prop :=
      let w := 3^e*p^f*squareControlTail S
      let d := w*squareControlTail U
      let m := (150*M)*3^(e+1)
      (∀ q∈U,q.Prime ∧ q%3=2 ∧ (q:ZMod m)= -1 ∧ max (B+5) w<q) ∧
      Odd d ∧ IsSquare d ∧ ¬5∣d ∧ d.factorization 3=e ∧ d.factorization p=f ∧
      (d.primeFactors.filter fun r => 4≤d.factorization r)={3,p} ∧
      squareSourcesOne d=S ∧ (squareSourcesOne d).card=e-1 ∧ ¬3∣f+1 ∧
      3*sigma 1 d≡5*d [MOD m] ∧
      (sigma 1 d).factorization 3+1=e ∧ (sigma 1 d).factorization 5=1 ∧
      5/3-ε<d.abundancyIndex ∧ d.abundancyIndex<5/3

/-- An arbitrary maximal split seed can be tuned while preserving its core. -/
theorem MaximalSplitSeed.exists_completion {M B e p f k : ℕ} {S : Finset ℕ}
    (s : MaximalSplitSeed M B e p f k S) (hM : 0<M) {ε : ℚ} (hε : 0<ε) :
    ∃ U : Finset ℕ, MaximalSplitCompletion M B e p f S U ε := by
  let u := 3^e*p^f
  let w := u*squareControlTail S
  let m := (150*M)*3^(e+1)
  have pp := s.supplierPrime
  have pb := s.supplierLarge
  have eh := s.threeHigh
  have fh := s.supplierHigh
  have mpos : 0<m := by dsimp [m]; positivity
  let _ : NeZero m := ⟨mpos.ne'⟩
  have um : 0<u := Nat.mul_pos (by positivity) (pow_pos pp.pos _)
  have prS (q : ℕ) (hq : q∈S) := (s.split q hq).1
  have fwS (q : ℕ) (hq : q∈S) : ¬q∣u :=
    Nat.not_dvd_of_pos_of_lt um ((le_max_right _ _).trans_lt (s.split q hq).2.1)
  have cutS (q : ℕ) (hq : q∈S) : B+5<q := (le_max_left _ _).trans_lt (s.split q hq).2.1
  have smod (q : ℕ) (hq : q∈S) : q%3=1 := ((s.split q hq).2.2).of_dvd (dvd_mul_right 3 m)
  have wm : 0<w := Nat.mul_pos um (squareControlTail_pos prS)
  have idx : 0<w.abundancyIndex := by
    rw [Nat.abundancyIndex,←sigma_one_apply]
    exact div_pos (by exact_mod_cast sigma_pos 1 w wm.ne') (by exact_mod_cast wm)
  obtain ⟨U,props,near,under⟩ := tune_prime_square_index (m:=m) idx s.deficient hε (max (B+5) w)
    (fun C R => exists_prime_product_gt (a:=(-1:ZMod m)) (by simp) C R)
  let d := w*squareControlTail U
  have prU (q : ℕ) (hq : q∈U) := (props q hq).1
  have fwU (q : ℕ) (hq : q∈U) : ¬q∣w :=
    Nat.not_dvd_of_pos_of_lt wm ((le_max_right _ _).trans_lt (props q hq).2.2)
  have cutU (q : ℕ) (hq : q∈U) : B+5<q := (le_max_left _ _).trans_lt (props q hq).2.2
  have div3 : 3∣m := (show 3∣150*M by omega).trans (dvd_mul_right _ _)
  have inert (q : ℕ) (hq : q∈U) : q%3=2 := by
    have z : ((q+1:ℕ):ZMod m)=0 := by push_cast; rw [(props q hq).2.1]; ring
    have dv := div3.trans ((ZMod.natCast_eq_zero_iff _ _).mp z)
    omega
  have vals (r : ℕ) :
      d.factorization r=if r∈U then 2 else if r∈S then 2 else
        (if 3=r then e else 0)+(if p=r then f else 0) := by
    dsimp only [d,w,u]
    rw [squareControl_factorization wm prU fwU,squareControl_factorization um prS fwS,index_seed_valuation pp]
  have dm : 0<d := Nat.mul_pos wm (squareControlTail_pos prU)
  have no5 : ¬5∣d := by
    have u5 : 5∉U := fun h => by have := cutU 5 h; omega
    have s5 : 5∉S := fun h => by have := cutS 5 h; omega
    have v5 : d.factorization 5=0 := by simp [vals,u5,s5,show p≠5 by omega]
    exact fun hd => (by have := (by decide : Nat.Prime 5).factorization_pos_of_dvd dm.ne' hd; omega)
  have s3 : 3∉S := fun h => by have := cutS 3 h; omega
  have u3 : 3∉U := fun h => by have := cutU 3 h; omega
  have v3 : d.factorization 3=e := by simp [vals,u3,s3,show p≠3 by omega]
  have pd : p∣u := dvd_mul_of_dvd_right (dvd_pow_self p (show f≠0 by omega)) (3^e)
  have sp : p∉S := fun h => fwS p h pd
  have up : p∉U := fun h => fwU p h (dvd_mul_of_dvd_left pd _)
  have vp : d.factorization p=f := by simp [vals,sp,up,show 3≠p by omega]
  have high : (d.primeFactors.filter fun r => 4≤d.factorization r)={3,p} := by
    dsimp only [d,w]
    rw [squareControl_highs wm prU fwU,squareControl_highs um prS fwS]
    ext r
    simp only [mem_filter,←Nat.support_factorization,Finsupp.mem_support_iff,u,index_seed_valuation pp,
      mem_insert,mem_singleton]
    by_cases eq3 : 3=r <;> by_cases eqp : p=r <;> simp_all <;> omega
  have eqS : squareSourcesOne d=S := by
    ext r
    constructor
    · intro hr
      obtain ⟨⟨_,not3,v⟩,mod⟩ := (show (r∈d.primeFactors ∧ r≠3 ∧ d.factorization r=2) ∧ r%3=1 from
        (mem_filter.mp hr).imp_left mem_filter.mp)
      by_contra ns
      have nu : r∉U := fun hu => by have := inert r hu; omega
      rw [vals] at v
      by_cases eq : p=r <;> simp [eq,nu,ns,Ne.symm not3] at v
      omega
    · intro hr
      have mod := smod r hr
      have nu : r∉U := fun hu => by have := inert r hu; omega
      have vr : d.factorization r=2 := by simp [vals,hr,nu]
      have mem : r∈d.primeFactors := Finsupp.mem_support_iff.mpr (by change d.factorization r≠0; omega)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,by omega,vr⟩,mod⟩
  have bal : 3*sigma 1 d≡5*d [MOD m] := by
    have seed : 3*sigma 1 w≡5*w [MOD m] := s.balance
    have zb : (3:ZMod m)*(sigma 1 w : ℕ)=5*w := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ m).mpr seed
    apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
    simpa only [d,Nat.cast_mul,Nat.cast_ofNat] using squareControl_balance prU fwU (fun q hq => (props q hq).2.1) zb
  obtain ⟨sig3,sig5⟩ := five_thirds_sigma_valuations_of_local_balance dm v3 no5 bal
  have ind := squareControl_index prU fwU
  change d.abundancyIndex=_ at ind
  rw [←ind] at near under
  obtain ⟨os,ss⟩ := odd_square_tail prS (fun q hq => by have := cutS q hq; omega)
  obtain ⟨ou,su⟩ := odd_square_tail prU (fun q hq => by have := cutU q hq; omega)
  have od : Odd d := ((((by decide : Odd 3).pow).mul (pp.odd_of_ne_two (by omega)).pow).mul os).mul ou
  have sd : IsSquare d := (((s.threeEven.isSquare_pow 3).mul (s.supplierEven.isSquare_pow p)).mul ss).mul su
  have lcop : ¬3∣f+1 := by rw [s.lengthEq]; have := s.unitThree; omega
  exact ⟨U,fun q hq => ⟨prU q hq,inert q hq,(props q hq).2⟩,
    od,sd,no5,v3,vp,high,eqS,(congrArg Finset.card eqS).trans s.count,lcop,bal,sig3,sig5,near,under⟩

/-- For each tolerance, modulus and cutoff, an odd square has two high primes,
exactly E−1 ordinary split squares, and a supplier length prime to three.
It realizes the prescribed balance and exact 3- and 5-adic valuations while
approaching five thirds from below. -/
theorem five_thirds_near_maximal_split (M B : ℕ) (hM : 0<M) {ε : ℚ} (hε : 0<ε) :
    ∃ (e p f k : ℕ) (S U : Finset ℕ), MaximalSplitSeed M B e p f k S ∧
      let w := 3^e*p^f*squareControlTail S
      let d := w*squareControlTail U
      let m := (150*M)*3^(e+1)
      (∀ q∈U,q.Prime ∧ q%3=2 ∧ (q:ZMod m)= -1 ∧ max (B+5) w<q) ∧
      Odd d ∧ IsSquare d ∧ ¬5∣d ∧ d.factorization 3=e ∧ d.factorization p=f ∧
      (d.primeFactors.filter fun r => 4≤d.factorization r)={3,p} ∧
      squareSourcesOne d=S ∧ (squareSourcesOne d).card=e-1 ∧ ¬3∣f+1 ∧
      3*sigma 1 d≡5*d [MOD m] ∧
      (sigma 1 d).factorization 3+1=e ∧ (sigma 1 d).factorization 5=1 ∧
      5/3-ε<d.abundancyIndex ∧ d.abundancyIndex<5/3 := by
  obtain ⟨e,p,f,k,S,s⟩ := exists_maximal_split_seed M B hM
  obtain ⟨U,hU⟩ := s.exists_completion hM hε
  exact ⟨e,p,f,k,S,U,s,hU⟩

/-- Each of the e−1 chosen split squares supplies exactly one copy of three. -/
theorem MaximalSplitSeed.split_sigma_three {M B e p f k q : ℕ} {S : Finset ℕ}
    (s : MaximalSplitSeed M B e p f k S) (hq : q∈S) : (sigma 1 (q^2)).factorization 3=1 := by
  obtain ⟨pr,_,res⟩ := s.split q hq
  have three : 3∣(150*M)*3^(e+1) := (show 3∣150*M by omega).trans (dvd_mul_right _ _)
  have nine : 9∣3*((150*M)*3^(e+1)) := Nat.mul_dvd_mul_left 3 three
  have mod9 : sigma 1 (q^2) ≡ 3 [MOD 9] := sigma_modEq_of_one pr (res.of_dvd nine) 2
  have dv := (mod9.dvd_iff (by decide : 3∣9)).mpr dvd_rfl
  have nd : ¬3^2∣sigma 1 (q^2) := fun h => (by decide : ¬9∣3) ((mod9.dvd_iff dvd_rfl).mp h)
  have nz := (sigma_pos 1 _ (pow_ne_zero 2 pr.ne_zero)).ne'
  have pos := Nat.prime_three.factorization_pos_of_dvd nz dv
  have small : ¬2≤(sigma 1 (q^2)).factorization 3 := fun h => nd ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr h)
  omega

/-- One square passes every test in an arbitrary prescribed finite collection
at the same time, with a chosen accuracy and a lower cutoff on the exponent. -/
theorem five_thirds_finite_tests_maximal_split (D : Finset ℕ) (hD : ∀ m∈D,0<m) (B : ℕ)
    {ε : ℚ} (hε : 0<ε) :
    ∃ d p : ℕ, Odd d ∧ IsSquare d ∧ ¬5∣d ∧ B<d.factorization 3 ∧
      (d.factorization 3+1).Prime ∧ p.Prime ∧ 10000<p ∧ p≡1 [MOD 15] ∧
      (d.primeFactors.filter fun r => 4≤d.factorization r)={3,p} ∧
      (squareSourcesOne d).card+1=d.factorization 3 ∧
      (∀ q∈squareSourcesOne d,(sigma 1 (q^2)).factorization 3=1) ∧
      ¬3∣d.factorization p+1 ∧ 5∣d.factorization p+1 ∧ ¬25∣d.factorization p+1 ∧
      (sigma 1 d).factorization 3+1=d.factorization 3 ∧ (sigma 1 d).factorization 5=1 ∧
      (∀ m∈D,3*sigma 1 d≡5*d [MOD m]) ∧ 5/3-ε<d.abundancyIndex ∧ d.abundancyIndex<5/3 := by
  let M := ∏ r∈D,r
  have mp : 0<M := prod_pos hD
  obtain ⟨e,p,f,k,S,U,s,_,od,sd,no5,e3,ef,high,eqS,num,lcop,bal,sv3,sv5,near,under⟩ :=
    five_thirds_near_maximal_split M B mp hε
  let d := 3^e*p^f*squareControlTail S*squareControlTail U
  refine ⟨d,p,od,sd,no5,e3 ▸ s.exponentLarge,e3 ▸ s.lengthPrime,s.supplierPrime,s.supplierLarge,
    s.supplierMod,high,?_,?_,ef ▸ lcop,?_,?_,e3 ▸ sv3,sv5,?_,near,under⟩
  · change (squareSourcesOne d).card=e-1 at num
    change d.factorization 3=e at e3
    have := s.threeHigh
    omega
  · intro q hq
    exact s.split_sigma_three (eqS ▸ hq)
  · rw [ef,s.lengthEq]; exact dvd_mul_right _ _
  · rw [ef,s.lengthEq]
    have := s.noFive
    omega
  · intro m hm
    have mm : m∣M := dvd_prod_of_mem id hm
    exact bal.of_dvd ((mm.trans (dvd_mul_left M 150)).trans (dvd_mul_right _ _))

end OddPerfect.FiveThirds
