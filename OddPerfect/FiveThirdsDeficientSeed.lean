module

public import OddPerfect.FiveThirdsArbitraryModulus
import all OddPerfect.FiveThirdsArbitraryModulus

/-!
# Deficient two-prime seeds with prescribed local valuations

BRANCH_MAP ROOT. Refute the conjunction of a fixed-modulus balance test and
any fixed index gap as an exclusion in the cap-two shape. This module supplies
a deficient seed whose congruence holds to one extra digit at both 3 and 5.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- For each modulus there is a two-prime seed with a large supplier, a prime
length at 3, and congruence precision sufficient to recover the exact
valuations at both 3 and 5. -/
theorem deficient_two_high_seed (M B : ℕ) (hM : 0<M) :
    ∃ e p f k : ℕ, (e+1).Prime ∧ B<e ∧ 4≤e ∧ Even e ∧
      p.Prime ∧ 10000<p ∧ p≡1 [MOD 15] ∧ 4≤f ∧ Even f ∧
      f+1=5*3^(e-1)*k ∧ k%3=1 ∧ ¬5∣k ∧
      let d := 3^e*p^f
      3*sigma 1 d ≡ 5*d [MOD (150*M)*3^(e+1)] ∧ d.abundancyIndex<13/8 := by
  obtain ⟨l, hbig, hl⟩ := Nat.exists_infinite_primes (150*M+B+5)
  let e := l-1
  have leq : e+1=l := Nat.sub_add_cancel hl.pos
  have ep : 4≤e := by omega
  have eb : B<e := by omega
  have ee : Even e := Nat.even_iff.mpr (by have := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega)); omega)
  let A := sigma 1 (3^e)
  let n := (150*M)*3^(e+1)
  have ac : A.Coprime (150*M) := three_sum_coprime hl (by positivity) (by omega)
  have a3 : A.Coprime 3 := ac.coprime_dvd_right (show 3∣150*M by omega)
  have an : A.Coprime n := ac.mul_right (a3.pow_right _)
  have npos : 0<n := by dsimp [n]; positivity
  have nbound : 2≤n := by
    have := Nat.le_mul_of_pos_right (150*M) (pow_pos (by decide : 0<3) (e+1))
    dsimp [n]; omega
  obtain ⟨p, hp, pbound, pm⟩ := Nat.exists_prime_gt_modEq_one 10000 npos.ne'
  have h150 : 150∣n := dvd_trans (dvd_mul_right 150 M) (dvd_mul_right (150*M) _)
  have p15 := pm.of_dvd (dvd_trans (by decide : 15∣150) h150)
  obtain ⟨k, kb, hk⟩ := large_length (T:=1) nbound an 1
  have a3mod : A ≡ 1 [MOD 3] := by
    change sigma 1 (3^e) ≡ 1 [MOD 3]
    rw [sigma_one_apply_prime_pow Nat.prime_three,geom_sum_succ]
    simp [Nat.ModEq]
  have k3 : k%3=1 := by
    have h := hk.of_dvd (dvd_trans (by decide : 3∣150) h150)
    simpa [Nat.ModEq] using (a3mod.mul_right k).symm.trans h
  have ku (r : ℕ) (h2 : 1<r) (hr : r∣150) : ¬r∣k := by
    intro hk'
    have d := (hk.of_dvd (dvd_trans hr h150)).dvd_iff (dvd_refl r)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) h2) (d.mp (dvd_mul_of_dvd_right hk' A))
  let t := 5*3^(e-1)
  let f := t*k-1
  have tp : 5≤t := by
    dsimp [t]
    have := Nat.le_mul_of_pos_right 5 (pow_pos (by decide : 0<3) (e-1))
    omega
  have tk : 5≤t*k := tp.trans (Nat.le_mul_of_pos_right t (by omega))
  have lf : f+1=t*k := Nat.sub_add_cancel (by omega)
  have lo : Odd (t*k) := ((by decide : Odd 5).mul ((by decide : Odd 3).pow)).mul
    (Nat.odd_iff.mpr (by have := ku 2 (by decide) (by decide); omega))
  have fe : Even f := Nat.even_iff.mpr (by have := Nat.odd_iff.mp lo; omega)
  refine ⟨e,p,f,k,leq ▸ hl,eb,ep,ee,hp,pbound,p15,by omega,fe,lf,k3,ku 5 (by decide) (by decide),?_,?_⟩
  · have hc := ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_left e |>.pow_right f
    change 3*sigma 1 (3^e*p^f) ≡ 5*(3^e*p^f) [MOD n]
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    have ps : sigma 1 (p^f) ≡ t*k [MOD n] := lf ▸ sigma_modEq_of_one hp pm f
    have rhs : 3*t=5*3^e := by
      dsimp [t]
      conv_rhs => rw [←Nat.sub_add_cancel (by omega : 1≤e),pow_succ]
      ring
    calc
      3*(A*sigma 1 (p^f)) ≡ 3*(A*(t*k)) [MOD n] := (ps.mul_left A).mul_left 3
      _ = 3*t*(A*k) := by ring
      _ ≡ 3*t [MOD n] := by simpa only [mul_one] using hk.mul_left (3*t)
      _ = 5*3^e := rhs
      _ ≡ 5*(3^e*p^f) [MOD n] := by simpa only [one_pow,mul_one] using ((pm.pow f).symm.mul_left (3^e)).mul_left 5
  · rw [index_prime_pair Nat.prime_three hp (by omega)]
    have h3 := componentAbundancy_lt_limit (by decide : 1<3) e
    have hp13 := (componentAbundancy_antitone (by decide : 0<13) (by omega : 13≤p) f).trans_lt
      (componentAbundancy_lt_limit (by decide : 1<13) f)
    have h := mul_lt_mul_of_pos_right h3 (zero_lt_one.trans_le (one_le_componentAbundancy p f))
    norm_num at h hp13
    linarith

end OddPerfect.FiveThirds
