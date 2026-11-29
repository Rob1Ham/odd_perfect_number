module

public import OddPerfect.FiveThirdsLength101
import all OddPerfect.FiveThirdsLength101
import OddPerfect.IndexComponent
import Mathlib.NumberTheory.FactorisationProperties

/-!
# A fixed modulus and a sharp index minimum at lengths divisible by 101

BRANCH_MAP: ROOT. Closure argument: Exclude every deficient five-thirds
candidate with 101 dividing its exponent length at three that passes a
single explicit modulus, and give a positive lower bound on its index gap
without assuming perfectness.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- The fixed modulus detecting this length progression. -/
@[expose] def length101Modulus : ℕ := 7*277*50316775668019759306202964023

/-- The joint divisor forced in every square passing the modular test. -/
@[expose] def length101Divisor : ℕ := 3^100*7^2*277^2*50316775668019759306202964023^2

/-- Positive squares on the specified length progression that pass the
single congruence and have no fourth-power base outside three and p. -/
def Length101ModularCandidate (d p : ℕ) : Prop :=
  0<d ∧ IsSquare d ∧ p%15=1 ∧
    (∀ r : ℕ, r.Prime → r^4∣d → r=3 ∨ r=p) ∧
    101∣d.factorization 3+1 ∧ 3*sigma 1 d≡5*d [MOD length101Modulus]

private theorem prime277 : Nat.Prime 277 := by norm_num
private theorem prime7 : Nat.Prime 7 := by decide

set_option maxRecDepth 2000 in
private theorem length101_first : length101Prime∣sigma 1 (3^100) := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  decide +kernel

private theorem length101_second : 277∣sigma 1 (length101Prime^2) := by
  rw [sigma_one_apply_prime_pow length101_prime]
  decide +kernel

private theorem length101_third : 7∣sigma 1 (277^2) := by
  rw [sigma_one_apply_prime_pow prime277]
  decide +kernel

private theorem exact_component_dvd {d q : ℕ} (hd : 0<d) (hq : q.Prime) (div : q∣d) :
    sigma 1 (q^d.factorization q)∣sigma 1 d := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ hd.ne']
  exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq,div,hd.ne'⟩)

private theorem pass_prime {d q : ℕ} (bal : 3*sigma 1 d≡5*d [MOD length101Modulus])
    (prime : q.Prime) (q5 : ¬q∣5) (mod : q∣length101Modulus) (hit : q∣sigma 1 d) : q∣d :=
  (prime.dvd_mul.mp ((bal.dvd_iff mod).mp (dvd_mul_of_dvd_right hit 3))).resolve_left q5

private theorem squared_prime {d p q : ℕ} (hd : 0<d) (sq : IsSquare d) (prime : q.Prime)
    (div : q∣d) (ne3 : q≠3) (nep : q≠p) (high : ∀ r : ℕ, r.Prime → r^4∣d → r=3 ∨ r=p) :
    d.factorization q=2 := by
  have pos := prime.factorization_pos_of_dvd hd.ne' div
  have ev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp sq q prime)
  have not4 : ¬4≤d.factorization q := fun h =>
    (high q prime ((prime.pow_dvd_iff_le_factorization hd.ne').mpr h)).elim ne3 nep
  omega

private theorem two_le_even {n : ℕ} (hp : 0<n) (he : n%2=0) : 2≤n := by omega

/-- The first block forces Q, its square forces 277, and that square forces 7.
The length at three also supplies at least one hundred copies of three. -/
theorem length101_forced_divisors {d p : ℕ} (candidate : Length101ModularCandidate d p) :
    50316775668019759306202964023∣d ∧ 277∣d ∧ 7∣d ∧ length101Divisor∣d := by
  obtain ⟨hd,sq,p15,high,len,bal⟩ := candidate
  have low := Nat.le_of_dvd (Nat.succ_pos _) len
  have e3 : 100≤d.factorization 3 := by omega
  have d3 : 3∣d := Nat.dvd_of_factorization_pos (by omega : d.factorization 3≠0)
  have qd := pass_prime bal length101_prime (by decide) (by decide)
    ((length101_first.trans (IndexComponent.sigma_dvd_of_length_dvd (e:=100) Nat.prime_three len)).trans
      (exact_component_dvd hd Nat.prime_three d3))
  have qne : length101Prime≠p := by
    have eq : length101Prime%15=8 := by decide
    omega
  have qv := squared_prime hd sq length101_prime qd (by decide) qne high
  have qσ := exact_component_dvd hd length101_prime qd
  rw [qv] at qσ
  have dd := pass_prime bal prime277 (by decide) (by decide) (length101_second.trans qσ)
  have dv := squared_prime hd sq prime277 dd (by decide) (by omega : 277≠p) high
  have dσ := exact_component_dvd hd prime277 dd
  rw [dv] at dσ
  have ds := pass_prime bal prime7 (by decide) (by decide) (length101_third.trans dσ)
  have sev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp sq 7 prime7)
  have sp := prime7.factorization_pos_of_dvd hd.ne' ds
  have n3 := (Nat.prime_three.pow_dvd_iff_le_factorization hd.ne').mpr e3
  have n7 := (prime7.pow_dvd_iff_le_factorization hd.ne').mpr (two_le_even sp sev)
  have n277 := (prime277.pow_dvd_iff_le_factorization hd.ne').mpr dv.ge
  have nq := (length101_prime.pow_dvd_iff_le_factorization hd.ne').mpr qv.ge
  have first := (by decide +kernel : Nat.Coprime (3^100) (7^2)).mul_dvd_of_dvd_of_dvd n3 n7
  have pair := (by decide +kernel : Nat.Coprime (3^100*7^2) (277^2)).mul_dvd_of_dvd_of_dvd first n277
  exact ⟨qd,dd,ds,(by decide +kernel : Nat.Coprime (3^100*7^2*277^2) (length101Prime^2)).mul_dvd_of_dvd_of_dvd pair nq⟩

private theorem index_three_parts {a b c u v w : ℕ}
    (cop : (a*b).Coprime c) (pair : a.Coprime b)
    (au : sigma 1 a=u) (bv : sigma 1 b=v) (cw : sigma 1 c=w) :
    (a*b*c).abundancyIndex=(u*v*w:ℕ)/(a*b*c:ℕ) := by
  rw [Nat.abundancyIndex,←sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime cop,
    isMultiplicative_sigma.map_mul_of_coprime pair,au,bv,cw]

private theorem numeric_index :
    (3^6*7^2*277^2 : ℕ).abundancyIndex=(76152589/43505343:ℚ) := by
  have three : sigma 1 (3^6)=1093 := by rw [sigma_one_apply_prime_pow Nat.prime_three]; decide +kernel
  have seven : sigma 1 (7^2)=57 := by rw [sigma_one_apply_prime_pow prime7]; decide +kernel
  have last : sigma 1 (277^2)=77007 := by rw [sigma_one_apply_prime_pow prime277]; decide +kernel
  exact (index_three_parts (by decide) (by decide) three seven last).trans (by decide +kernel)

/-- Every accepted square has index greater than seven quarters, a gap
strictly greater than one twelfth above the target five thirds. -/
theorem length101_modular_index_gap {d p : ℕ} (candidate : Length101ModularCandidate d p) :
    (7/4:ℚ)<d.abundancyIndex ∧ (1/12:ℚ)<d.abundancyIndex-5/3 := by
  have dv := (length101_forced_divisors candidate).2.2.2
  have small : 3^6*7^2*277^2∣length101Divisor := by decide +kernel
  have lower := Nat.abundancyIndex_le_of_dvd candidate.1.ne' (small.trans dv)
  rw [numeric_index] at lower
  constructor <;> linarith

private theorem divisor_values (r : ℕ) :
    length101Divisor.factorization r = (if 3=r then 100 else 0)+(if 7=r then 2 else 0)+
      (if 277=r then 2 else 0)+(if length101Prime=r then 2 else 0) := by
  simp only [length101Divisor,
    Nat.factorization_mul (by decide : (3^100*7^2*277^2:ℕ)≠0) (by decide : length101Prime^2≠0),
    Nat.factorization_mul (by decide : (3^100*7^2:ℕ)≠0) (by decide : (277^2:ℕ)≠0),
    Nat.factorization_mul (by decide : (3^100:ℕ)≠0) (by decide : (7^2:ℕ)≠0),
    Nat.prime_three.factorization_pow,prime7.factorization_pow,prime277.factorization_pow,
    length101_prime.factorization_pow,Finsupp.add_apply,Finsupp.single_apply]

/-- The joint divisor passes the modular test itself, with 31 as the
permitted second high base. It therefore realizes the minimum index. -/
theorem length101_minimizer_passes : Length101ModularCandidate length101Divisor 31 := by
  have nz : 0<length101Divisor := by decide +kernel
  have v3 : length101Divisor.factorization 3=100 := by rw [divisor_values]; decide
  have v7 : length101Divisor.factorization 7=2 := by rw [divisor_values]; decide
  have v277 : length101Divisor.factorization 277=2 := by rw [divisor_values]; decide
  have vq : length101Divisor.factorization length101Prime=2 := by rw [divisor_values]; decide
  have sig (q : ℕ) (prime : q.Prime) (dq : q∣length101Divisor) := exact_component_dvd nz prime dq
  have a := sig 3 Nat.prime_three (by decide +kernel)
  have b := sig length101Prime length101_prime (by decide +kernel)
  have c := sig 277 prime277 (by decide +kernel)
  rw [v3] at a
  rw [vq] at b
  rw [v277] at c
  have h7 := length101_third.trans c
  have h277 := length101_second.trans b
  have hq := length101_first.trans a
  have left := (by decide : Nat.Coprime 7 277).mul_dvd_of_dvd_of_dvd h7 h277
  have all : length101Modulus∣sigma 1 length101Divisor :=
    (by decide : Nat.Coprime (7*277) length101Prime).mul_dvd_of_dvd_of_dvd left hq
  have div : length101Modulus∣length101Divisor := by decide +kernel
  refine ⟨nz,⟨3^50*7*277*length101Prime,by decide +kernel⟩,by decide,?_,by rw [v3],?_⟩
  · intro r prime hp
    have hv := (prime.pow_dvd_iff_le_factorization nz.ne').mp hp
    by_cases r3 : r=3
    · exact Or.inl r3
    exfalso
    by_cases rs : r=7
    · rw [rs,v7] at hv; omega
    by_cases rt : r=277
    · rw [rt,v277] at hv; omega
    by_cases rq : r=length101Prime
    · rw [rq,vq] at hv; omega
    simp [divisor_values,Ne.symm r3,Ne.symm rs,Ne.symm rt,Ne.symm rq] at hv
  · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right all 3)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right div 5)).symm

/-- The minimizing candidate is odd and coprime to five. -/
theorem length101_minimizer_parity : Odd length101Divisor ∧ ¬5∣length101Divisor := by
  exact ⟨Nat.odd_iff.mpr (by decide +kernel),by decide +kernel⟩

theorem length101_minimum_index {d p : ℕ} (candidate : Length101ModularCandidate d p) :
    length101Divisor.abundancyIndex≤d.abundancyIndex :=
  Nat.abundancyIndex_le_of_dvd candidate.1.ne' (length101_forced_divisors candidate).2.2.2

end OddPerfect.FiveThirds
