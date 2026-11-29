module

public import OddPerfect.FiveThirdsDeficientSeed
public import OddPerfect.FiveThirdsPrimeReciprocals
public import OddPerfect.FiveThirdsIndexTuning
public import OddPerfect.FiveThirdsSquareTailControl
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Odd squares approaching five-thirds with arbitrary local precision

BRANCH_MAP: ROOT. Refute the conjunction of a fixed-modulus balance test and
any fixed index gap as an exclusion in the cap-two shape. The local balance
holds at the specified precision, whereas the true index is strictly deficient.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem index_seed_valuation {e p f : ℕ} (hp : p.Prime) (r : ℕ) :
    (3^e*p^f).factorization r=(if 3=r then e else 0)+(if p=r then f else 0) := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hp.ne_zero),Finsupp.add_apply,
    Nat.prime_three.factorization_pow,hp.factorization_pow,Finsupp.single_apply,Finsupp.single_apply]

private theorem valuation_eq_of_local_precision {a b m r v : ℕ} (hr : r.Prime)
    (ha : a≠0) (hb : b≠0) (hm : a≡b [MOD m]) (hprec : r^(v+1)∣m)
    (hv : b.factorization r=v) : a.factorization r=v := by
  have track (i : ℕ) (hi : i≤v+1) : i≤a.factorization r ↔ i≤b.factorization r :=
    (hr.pow_dvd_iff_le_factorization ha).symm.trans <|
      (hm.dvd_iff ((pow_dvd_pow r hi).trans hprec)).trans (hr.pow_dvd_iff_le_factorization hb)
  have lo := track v (by omega)
  have hi := track (v+1) le_rfl
  omega

/-- The extra precision in the modular balance recovers the exact
3- and 5-adic valuations of the divisor sum. -/
theorem five_thirds_sigma_valuations_of_local_balance {d e M : ℕ} (hd : 0<d)
    (v3 : d.factorization 3=e) (no5 : ¬5∣d)
    (bal : 3*sigma 1 d ≡ 5*d [MOD (150*M)*3^(e+1)]) :
    (sigma 1 d).factorization 3+1=e ∧ (sigma 1 d).factorization 5=1 := by
  have sig := (sigma_pos 1 d hd.ne').ne'
  have a : 3*sigma 1 d≠0 := Nat.mul_ne_zero (by decide) sig
  have b : 5*d≠0 := Nat.mul_ne_zero (by decide) hd.ne'
  have v3b : (5*d).factorization 3=e := by
    rw [Nat.factorization_mul (by decide) hd.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣5),zero_add,v3]
  have v5b : (5*d).factorization 5=1 := by
    rw [Nat.factorization_mul (by decide) hd.ne',Finsupp.add_apply,
      (by decide : Nat.Prime 5).factorization_self,Nat.factorization_eq_zero_of_not_dvd no5,add_zero]
  have h3 := valuation_eq_of_local_precision Nat.prime_three a b bal
    (dvd_mul_left (3^(e+1)) (150*M)) v3b
  have h5 := valuation_eq_of_local_precision (by decide : Nat.Prime 5) a b bal
    (((by decide : 5^(1+1)∣150).trans (dvd_mul_right 150 M)).trans (dvd_mul_right (150*M) _)) v5b
  rw [Nat.factorization_mul (by decide) sig,Finsupp.add_apply,Nat.prime_three.factorization_self] at h3
  rw [Nat.factorization_mul (by decide) sig,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣3),zero_add] at h5
  exact ⟨by omega,h5⟩

/-- For any accuracy, modulus and cutoff, there is an odd square in the
two-high shape whose index approaches five-thirds strictly from below.
Its sum-of-divisors congruence holds at a modulus divisible by the requested
modulus and by an extra power of both 3 and 5. -/
theorem five_thirds_arbitrarily_close_two_high (M B : ℕ) (hM : 0<M) {ε : ℚ} (hε : 0<ε) :
    ∃ (e p f k : ℕ) (S : Finset ℕ), (e+1).Prime ∧ B<e ∧ 4≤e ∧ Even e ∧
      p.Prime ∧ 10000<p ∧ p≡1 [MOD 15] ∧ 4≤f ∧ Even f ∧
      f+1=5*3^(e-1)*k ∧ k%3=1 ∧ ¬5∣k ∧
      let u := 3^e*p^f
      let d := u*squareControlTail S
      let m := (150*M)*3^(e+1)
      (∀ q∈S, q.Prime ∧ (q:ZMod m) = -1 ∧ max (B+5) u < q) ∧
      Odd d ∧ IsSquare d ∧ ¬5∣d ∧
      (∀ r, d.factorization r=if r∈S then 2 else
        (if 3=r then e else 0)+(if p=r then f else 0)) ∧
      (d.primeFactors.filter fun r => 4≤d.factorization r)={3,p} ∧
      3*sigma 1 d ≡ 5*d [MOD m] ∧
      (sigma 1 d).factorization 3+1=e ∧ (sigma 1 d).factorization 5=1 ∧
      5/3-ε<d.abundancyIndex ∧ d.abundancyIndex<5/3 := by
  obtain ⟨e,p,f,k,el,eb,ef,ee,hp,pb,p15,ff,fe,fl,k3,k5,seed,defic⟩ :=
    deficient_two_high_seed M B hM
  let u := 3^e*p^f
  let m := (150*M)*3^(e+1)
  have hu : 0<u := Nat.mul_pos (by positivity) (pow_pos hp.pos _)
  have hI : 0<u.abundancyIndex := by
    rw [Nat.abundancyIndex,←sigma_one_apply]
    exact div_pos (by exact_mod_cast sigma_pos 1 u hu.ne') (by exact_mod_cast hu)
  have hi : u.abundancyIndex<13/8 := defic
  have hm : 0<m := by dsimp [m]; positivity
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨S,props,near,under⟩ := tune_prime_square_index (m:=m) hI (lt_trans hi (by norm_num)) hε
    (max (B+5) u) (fun C R => exists_prime_product_gt (a:=(-1:ZMod m)) (by simp) C R)
  let d := u*squareControlTail S
  have dp : 0<d := Nat.mul_pos hu (squareControlTail_pos fun q hq => (props q hq).1)
  have fresh {q : ℕ} (hq : q∈S) : u<q :=
    (le_max_right _ _).trans_lt (props q hq).2.2
  have large {q : ℕ} (hq : q∈S) : B+5<q :=
    (le_max_left _ _).trans_lt (props q hq).2.2
  have pr (q : ℕ) (hq : q∈S) := (props q hq).1
  have hf (q : ℕ) (hq : q∈S) : ¬q∣u := Nat.not_dvd_of_pos_of_lt hu (fresh hq)
  have vals (r : ℕ) : d.factorization r=if r∈S then 2 else
      (if 3=r then e else 0)+(if p=r then f else 0) := by
    dsimp only [d]
    rw [squareControl_factorization hu pr hf]
    simp only [u,index_seed_valuation hp]
  have hoTail : Odd (squareControlTail S) := by
    apply Nat.coprime_two_left.mp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact ((pr q hq).odd_of_ne_two (by have := large hq; omega)).coprime_two_left.pow_right _
  have hsqTail : IsSquare (squareControlTail S) := by
    rw [squareControlTail,Finset.prod_pow]
    exact (by decide : Even 2).isSquare_pow _
  have no5 : ¬5∣d := by
    have out : 5∉S := fun hm => by have := large hm; omega
    have v5 : d.factorization 5=0 := by simp [vals,out,show p≠5 by omega]
    intro hd
    have pos := (by decide : Nat.Prime 5).factorization_pos_of_dvd dp.ne' hd
    omega
  have highs : (d.primeFactors.filter fun r => 4≤d.factorization r)={3,p} := by
    dsimp only [d]
    rw [squareControl_highs hu pr hf]
    ext r
    simp only [mem_filter,←Nat.support_factorization,Finsupp.mem_support_iff,
      u,index_seed_valuation hp,mem_insert,mem_singleton]
    by_cases h3 : 3=r <;> by_cases hpr : p=r <;> simp_all <;> omega
  change 3*sigma 1 u ≡ 5*u [MOD m] at seed
  have zb : (3:ZMod m)*(sigma 1 u : ℕ)=5*u := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ m).mpr seed
  have bal : 3*sigma 1 d ≡ 5*d [MOD m] := by
    dsimp only [d]
    apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      squareControl_balance pr hf (fun q hq => (props q hq).2.1) zb
  have out3 : 3∉S := fun hm => by have := large hm; omega
  have v3 : d.factorization 3=e := by simp [vals,out3,show p≠3 by omega]
  obtain ⟨sig3,sig5⟩ := five_thirds_sigma_valuations_of_local_balance dp v3 no5 bal
  have ind := squareControl_index pr hf
  change d.abundancyIndex=_ at ind
  rw [←ind] at near under
  exact ⟨e,p,f,k,S,el,eb,ef,ee,hp,pb,p15,ff,fe,fl,k3,k5,props,
    (((by decide : Odd 3).pow).mul (hp.odd_of_ne_two (by omega)).pow).mul hoTail,
    ((ee.isSquare_pow 3).mul (fe.isSquare_pow p)).mul hsqTail,no5,vals,highs,bal,sig3,sig5,near,under⟩

/-- The classical approximation of perfect abundancy by odd integers, here
obtained from the fixed-modulus, two-high construction. -/
theorem odd_abundancy_arbitrarily_close_to_two {δ : ℚ} (hδ : 0<δ) :
    ∃ N : ℕ, Odd N ∧ 2-δ<N.abundancyIndex ∧ N.abundancyIndex<2 := by
  obtain ⟨e,p,f,k,S,_,_,_,_,_,_,_,_,_,_,_,_,_,odd,_,no5,_,_,_,_,_,near,under⟩ :=
    five_thirds_arbitrarily_close_two_high 1 0 (by decide) (show 0<5*δ/6 by positivity)
  let d := 3^e*p^f*squareControlTail S
  change 5/3-5*δ/6<d.abundancyIndex at near
  change d.abundancyIndex<5/3 at under
  have val : (5*d).abundancyIndex=(6/5:ℚ)*d.abundancyIndex := by
    have cop := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr no5
    rw [Nat.abundancyIndex,Nat.abundancyIndex,←sigma_one_apply,←sigma_one_apply,
      isMultiplicative_sigma.map_mul_of_coprime cop]
    have h5 : sigma 1 5=6 := by decide
    simp only [h5,Nat.cast_mul,Nat.cast_ofNat]
    ring
  exact ⟨5*d,(by decide : Odd 5).mul odd,by rw [val]; linarith,by rw [val]; linarith⟩

/-- Real tolerances follow by choosing a smaller positive rational one. -/
theorem odd_abundancy_arbitrarily_close_to_two_real {δ : ℝ} (hδ : 0<δ) :
    ∃ N : ℕ, Odd N ∧ 2-δ<(N.abundancyIndex:ℝ) ∧ (N.abundancyIndex:ℝ)<2 := by
  obtain ⟨ε,hε,he⟩ := exists_rat_btwn hδ
  have ep : 0<ε := by exact_mod_cast hε
  obtain ⟨N,odd,near,under⟩ := odd_abundancy_arbitrarily_close_to_two ep
  have hnear : (2:ℝ)-(ε:ℝ)<N.abundancyIndex := by exact_mod_cast near
  refine ⟨N,odd,by linarith,?_⟩
  exact_mod_cast under

end OddPerfect.FiveThirds
