module

public import OddPerfect.FiveThirdsEightCover
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime

/-!
# Exponents at the possible least primes 41 and 47

BRANCH_MAP: A1.
Closure: exclude all exponents below 22 at 47 and at the least prime 41 of an
eight-prime support. Two forced primes cannot occupy its single middle slot.
-/
public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem prime47out : Nat.Prime 46808539630950829 := by
  primality (cert := .witnesses [
    .lucas {root := 10, primeFactors := [2,3,19,59,3479671396889]},
    .lucas {root := 3, primeFactors := [2,434958924611]},
    .lucas {root := 2, primeFactors := [2,5,7,6213698923]},
    .lucas {root := 2, primeFactors := [2,3,103,1879,5351]}])
    [(by norm_num : Nat.Prime 1879),(by norm_num : Nat.Prime 5351)]

private theorem prime41out : Nat.Prime 17615988547 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,137,401,4111]}])
    [(by norm_num : Nat.Prime 4111)]

private theorem reject_at {u p q e : ℕ} (hu : u≠0) (h : ResidualBalance u)
    (hs : ∀ z ∈ u.primeFactors, z%3=2) (hp : p∈u.primeFactors) (hq : q.Prime)
    (h13 : q≠13) (h61 : q≠61) (bad : q<29 ∨ q%3=1)
    (hd : q ∣ ∑ i ∈ range (e+1), p^i) : u.factorization p ≠ e := by
  intro he
  have hn := residual_no_forbidden_output hu h hs
    (fun z hz => residual_prime_ge_twenty_nine hu h hz) hp hq h13 h61 bad
  rw [he,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)] at hn
  exact hn hd

private theorem small_cases {e : ℕ} (hl : 4≤e) (hm : e%6=0 ∨ e%6=4) (hh : e<22) :
    e=4 ∨ e=6 ∨ e=10 ∨ e=12 ∨ e=16 ∨ e=18 := by omega

/-- This bound at 47 holds at every support size. -/
theorem forty_seven_exponent_ge_twenty_two {u : ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ z ∈ u.primeFactors, z%3=2) (hp : 47∈u.primeFactors) :
    22 ≤ u.factorization 47 := by
  have adm := freeBases_admissible (P:=0) hu hsq h hs 47 (mem_freeBases.mpr ⟨hp,by decide,by decide,by decide⟩)
  by_contra! small
  rcases small_cases adm.2.2.2.2.2.1 adm.2.2.2.2.2.2.1 small with H|H|H|H|H|H
  · exact reject_at (q:=11) hu h hs hp (by decide) (by decide) (by decide) (by decide) (by decide) H
  · exact reject_at (q:=43) hu h hs hp (by decide) (by decide) (by decide) (by decide) (by decide) H
  · exact reject_at (q:=134707) hu h hs hp (by norm_num) (by decide) (by decide) (by decide) (by decide) H
  · exact reject_at (q:=14050609) hu h hs hp (by norm_num) (by decide) (by decide) (by decide) (by decide) H
  · exact reject_at (q:=3571) hu h hs hp (by norm_num) (by decide) (by decide) (by decide) (by decide) H
  · exact reject_at (q:=46808539630950829) hu h hs hp prime47out (by decide) (by decide) (by decide) (by decide) H

/-- Before counting other components, sixteen is the only possible exponent below 22 at 41. -/
theorem forty_one_exponent_gap {u : ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ z ∈ u.primeFactors, z%3=2) (hp : 41∈u.primeFactors) :
    u.factorization 41 = 16 ∨ 22 ≤ u.factorization 41 := by
  have adm := freeBases_admissible (P:=0) hu hsq h hs 41 (mem_freeBases.mpr ⟨hp,by decide,by decide,by decide⟩)
  by_contra! HH
  rcases small_cases adm.2.2.2.2.2.1 adm.2.2.2.2.2.2.1 HH.2 with H|H|H|H|H|H
  · exact reject_at (q:=5) hu h hs hp (by decide) (by decide) (by decide) (by decide) (by decide) H
  · exact reject_at (q:=43) hu h hs hp (by decide) (by decide) (by decide) (by decide) (by decide) H
  · exact reject_at (q:=23) hu h hs hp (by decide) (by decide) (by decide) (by decide) (by decide) H
  · exact reject_at (q:=17615988547) hu h hs hp prime41out (by decide) (by decide) (by decide) (by decide) H
  · exact HH.1 H
  · exact reject_at (q:=12541) hu h hs hp (by norm_num) (by decide) (by decide) (by decide) (by decide) H

/-- The two prime divisors of σ(41¹⁶) both have to equal the same free prime. -/
theorem eight_forty_one_exponent_ge_twenty_two {u P b c d x : ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ z ∈ u.primeFactors, z%3=2) (hP : P∈u.primeFactors)
    (hbig : 10^31<P) (hf : freeBases u P=[41,b,c,d,x]) : 22≤u.factorization 41 := by
  have hp := (mem_freeBases.mp (by simp [hf] : 41 ∈ freeBases u P)).1
  apply (forty_one_exponent_gap hu hsq h hs hp).resolve_left
  intro he
  have hcut : 7000000000000 < P := (by decide : 7000000000000 < 10^31).trans hbig
  obtain ⟨hb,hc,hd⟩ := EightCover.smaller_bases hu hsq h hs hP hcut hf (by decide)
  have one {q : ℕ} (hq : q.Prime) (low : 12000000 < q) (hi : q < 10^31)
      (hg : q ∣ ∑ i ∈ range 17, (41:ℕ)^i) : q=x := by
    have div : q ∣ sigma 1 (41^u.factorization 41) := by
      rwa [he,sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]
    have out : q ∣ sigma 1 u := by
      rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hu]
      exact div.trans (dvd_prod_of_mem _ hp)
    have inU : q ∣ u := (hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right out (131*21491))).resolve_left
      (fun hdiv => by have := Nat.le_of_dvd (by decide : 0<13*61^3) hdiv; omega)
    have hfree : q ∈ freeBases u P := mem_freeBases.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq,inU,hu⟩,by omega,by omega,by omega⟩
    rw [hf] at hfree
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hfree
    rcases hfree with rfl|rfl|rfl|rfl|rfl <;> omega
  have q1 : Nat.Prime 201815909 := by
    primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,17,37,1637]}])
      [(by norm_num : Nat.Prime 1637)]
  have q2 : Nat.Prime 323824851129646973 := by
    primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,17,1409,6007,6547,12277]}])
      [(by norm_num : Nat.Prime 1409),(by norm_num : Nat.Prime 6007),
       (by norm_num : Nat.Prime 6547),(by norm_num : Nat.Prime 12277)]
  have ex := one q1 (by decide) (by decide) (by decide)
  have ey := one q2 (by decide) (by decide) (by decide)
  omega

end OddPerfect.FiveThirds
