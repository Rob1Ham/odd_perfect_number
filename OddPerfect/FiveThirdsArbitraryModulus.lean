module

public import OddPerfect.SpoofAbundancy
public import OddPerfect.Order
public import OddPerfect.Euler
public import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.FieldTheory.Finite.Basic

/-!
# Strictly deficient squares realizing the five-thirds congruence at any modulus

BRANCH_MAP: ROOT. Closure argument: refute every criterion using only the value
of 3σ(d)−5d modulo a fixed positive integer by producing actual, strictly
deficient odd squares in its zero class. At each modulus one pair of prime
bases works above every bound.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem three_sum_coprime {q n : ℕ} (hq : q.Prime) (hn : 0<n) (hlt : n<q) :
    (sigma 1 (3^(q-1))).Coprime n := by
  by_contra h
  obtain ⟨r,hr,hd,hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hrq := Nat.le_of_dvd hn hrn
  let : Fact r.Prime := ⟨hr⟩
  rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff Nat.prime_three hr,
    Nat.sub_add_cancel hq.pos] at hd
  split at hd
  · have := Nat.le_of_dvd hq.pos hd
    have := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
    omega
  · rename_i ne
    have ord := ((Nat.dvd_prime hq).mp hd).resolve_left (fun eq => ne (orderOf_eq_one_iff.mp eq))
    have nz : ((3:ℕ) : ZMod r) ≠ 0 := by
      intro hz
      rw [hz,orderOf_zero] at ord
      have := hq.pos
      omega
    have hcard := ZMod.orderOf_dvd_card_sub_one nz
    rw [ord] at hcard
    have := Nat.le_of_dvd (by have := hr.one_lt; omega : 0<r-1) hcard
    omega

private theorem large_length {n A T : ℕ} (hn : 2≤n) (hc : A.Coprime n) (B : ℕ) :
    ∃ L : ℕ, B+1<L ∧ A*L ≡ T [MOD n] := by
  let v := ((A:ZMod n)⁻¹).val
  let w := v*T
  refine ⟨w+n*(B+2),?_,?_⟩
  · have := Nat.mul_le_mul_right (B+2) hn
    omega
  · apply (ZMod.natCast_eq_natCast_iff _ _ n).mp
    have h : (A:ZMod n)*(v:ZMod n)=1 := ZMod.mul_val_inv hc
    simp only [w,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,←mul_assoc,h,one_mul]

private theorem index_prime_pair {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    (p^a*q^b).abundancyIndex=componentAbundancy p a*componentAbundancy q b := by
  have hc := ((Nat.coprime_primes hp hq).mpr hne).pow_left a |>.pow_right b
  rw [Nat.abundancyIndex,←sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime hc,
    sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hq,componentAbundancy_eq hp.pos,
    componentAbundancy_eq hq.pos]
  push_cast
  ring

/-- One pair of prime bases and one fixed three-exponent suffice at each modulus.
Only the even exponent at the other prime varies with the required size. -/
theorem arbitrary_modulus_prime_pair {M : ℕ} (hM : 0<M) :
    ∃ q : ℕ, q.Prime ∧ 11<q ∧ q≡1 [MOD 2*M] ∧ ∀ B : ℕ, ∃ f : ℕ, 0<f ∧ Even f ∧
      let d := 3^(q-1)*q^f
      B<d ∧ Odd d ∧ IsSquare d ∧ d.primeFactors={3,q} ∧
        3*sigma 1 d ≡ 5*d [MOD 2*M] ∧ d.abundancyIndex<13/8 := by
  obtain ⟨q,hq,hmax,hq1⟩ := Nat.exists_prime_gt_modEq_one (max (2*M) 11) (by omega : 2*M≠0)
  have q11 : 11<q := lt_of_le_of_lt (le_max_right _ _) hmax
  have qM : 2*M<q := lt_of_le_of_lt (le_max_left _ _) hmax
  have qo := hq.odd_of_ne_two (by omega)
  have q13 : 13≤q := by have := Nat.odd_iff.mp qo; omega
  let E := q-1
  let A := sigma 1 (3^E)
  let T := 5*3^(E-1)
  have ep : 0<E := by dsimp [E]; omega
  have ee : Even E := Nat.even_iff.mpr (by dsimp [E]; have := Nat.odd_iff.mp qo; omega)
  have cop := three_sum_coprime hq (by omega : 0<2*M) qM
  refine ⟨q,hq,q11,hq1,?_⟩
  intro B
  obtain ⟨L,ll,modL⟩ := large_length (T:=T) (by omega : 2≤2*M) cop B
  change A*L ≡ T [MOD 2*M] at modL
  have targetOdd : Odd T := (by decide : Odd 5).mul ((by decide : Odd 3).pow)
  have lmod := modL.of_dvd (dvd_mul_right 2 M)
  change (A*L)%2=T%2 at lmod
  have lo : Odd L := (Nat.odd_mul.mp (Nat.odd_iff.mpr (Eq.trans lmod (Nat.odd_iff.mp targetOdd)))).2
  let f := L-1
  have fp : 0<f := by dsimp [f]; omega
  have fe : Even f := Nat.even_iff.mpr (by dsimp [f]; have := Nat.odd_iff.mp lo; omega)
  have ne : (3:ℕ)≠q := by omega
  let d := 3^E*q^f
  refine ⟨f,fp,fe,?_,(Odd.mul ((by decide : Odd 3).pow) qo.pow),
    (ee.isSquare_pow 3).mul (fe.isSquare_pow q),?_,?_,?_⟩
  · have size : f<q^f := Nat.lt_pow_self hq.one_lt
    have mul := Nat.le_mul_of_pos_left (q^f) (pow_pos (by decide : 0<3) E)
    dsimp [f] at size
    dsimp [E,f] at mul ⊢
    omega
  · change (3^E*q^f).primeFactors=_
    rw [Nat.primeFactors_mul (by positivity) (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_prime_pow ep.ne' Nat.prime_three,Nat.primeFactors_prime_pow fp.ne' hq]
    simp
  · have hc := ((Nat.coprime_primes Nat.prime_three hq).mpr ne).pow_left E |>.pow_right f
    change 3*sigma 1 (3^E*q^f) ≡ 5*(3^E*q^f) [MOD 2*M]
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    have sumq : sigma 1 (q^f) ≡ L [MOD 2*M] := by
      simpa only [f,Nat.sub_add_cancel (by omega : 1≤L)] using sigma_modEq_of_one hq hq1 f
    have power : q^f ≡ 1 [MOD 2*M] := by simpa only [one_pow] using hq1.pow f
    have e : 3*T=5*3^E := by
      dsimp [T]
      nth_rw 2 [← Nat.sub_add_cancel (show 1≤E from ep)]
      rw [pow_succ]
      ring
    calc
      3*(sigma 1 (3^E)*sigma 1 (q^f)) ≡ 3*(A*L) [MOD 2*M] := (sumq.mul_left A).mul_left 3
      _ ≡ 3*T [MOD 2*M] := modL.mul_left 3
      _ = 5*3^E := e
      _ ≡ 5*(3^E*q^f) [MOD 2*M] := by simpa only [mul_one] using (power.symm.mul_left (3^E)).mul_left 5
  · change (3^E*q^f).abundancyIndex<_
    rw [index_prime_pair Nat.prime_three hq ne]
    have h3 := componentAbundancy_lt_limit (by decide : 1<3) E
    have hq13 := (componentAbundancy_antitone (by decide : 0<13) q13 f).trans_lt
      (componentAbundancy_lt_limit (by decide : 1<13) f)
    have h := mul_lt_mul_of_pos_right h3 (zero_lt_one.trans_le (one_le_componentAbundancy q f))
    norm_num at h hq13
    linarith

/-- Every fixed positive modulus accepts arbitrarily large two-prime odd squares
whose actual abundancy is below 13/8. -/
theorem arbitrary_modulus_five_thirds {M : ℕ} (hM : 0<M) (B : ℕ) :
    ∃ d : ℕ, B<d ∧ Odd d ∧ IsSquare d ∧ d.primeFactors.card=2 ∧
      3*sigma 1 d ≡ 5*d [MOD M] ∧ d.abundancyIndex<13/8 := by
  obtain ⟨q,_,q11,_,s⟩ := arbitrary_modulus_prime_pair hM
  obtain ⟨f,_,_,gt,odd,sq,supp,cong,idx⟩ := s B
  refine ⟨_,gt,odd,sq,?_,cong.of_dvd (dvd_mul_left M 2),idx⟩
  rw [supp]
  simp [show 3≠q by omega]

/-- Reattaching five produces arbitrarily large deficient odd integers with
exactly three prime factors which satisfy the perfect-number congruence. -/
theorem arbitrary_modulus_deficient_odd {M : ℕ} (hM : 0<M) (B : ℕ) :
    ∃ N : ℕ, B<N ∧ Odd N ∧ N.primeFactors.card=3 ∧ N.Deficient ∧
      sigma 1 N ≡ 2*N [MOD M] := by
  obtain ⟨q,_,q11,_,s⟩ := arbitrary_modulus_prime_pair hM
  obtain ⟨f,_,_,gt,od,_,supp,cong,idx⟩ := s B
  let d := 3^(q-1)*q^f
  change B<d at gt
  change Odd d at od
  change d.primeFactors={3,q} at supp
  change d.abundancyIndex<13/8 at idx
  change 3*sigma 1 d ≡ 5*d [MOD 2*M] at cong
  have dp : 0<d := by omega
  have five : Nat.Prime 5 := by decide
  have nc : Nat.Coprime 5 d := five.coprime_iff_not_dvd.mpr (fun dv => by
    have mem := Nat.mem_primeFactors.mpr ⟨five,dv,dp.ne'⟩
    rw [supp] at mem
    simp [show 5≠q by omega] at mem)
  have hs : sigma 1 (5*d)=6*sigma 1 d := by
    rw [isMultiplicative_sigma.map_mul_of_coprime nc,show sigma 1 5=6 by rw [sigma_one_apply]; decide]
  refine ⟨5*d,by omega,(by decide : Odd 5).mul od,?_,?_,?_⟩
  · rw [Nat.primeFactors_mul (by decide) dp.ne',five.primeFactors,supp]
    simp [show 5≠q by omega,show 3≠q by omega]
  · have dQ : (0:ℚ)<d := by exact_mod_cast dp
    rw [Nat.abundancyIndex,←sigma_one_apply,div_lt_div_iff₀ dQ (by norm_num)] at idx
    have less : sigma 1 d*8<13*d := by exact_mod_cast idx
    have hN : sigma 1 (5*d)<2*(5*d) := by omega
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at hN
    unfold Nat.Deficient
    omega
  · rw [hs]
    have h := (cong.of_dvd (dvd_mul_left M 2)).mul_left 2
    simpa only [←mul_assoc,show (2:ℕ)*3=6 by decide] using h

end OddPerfect.FiveThirds
