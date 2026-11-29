module

public import OddPerfect.PerfectBrunOmissions
public import OddPerfect.FiveThirdsBrunAbsorb
public import OddPerfect.FiveThirdsBrunMainEstimate
public import OddPerfect.IndexComponent
import all OddPerfect.FiveThirdsBrunResidues
import all OddPerfect.FiveThirdsBrunFiniteBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniform counts of prime components with length divisible by three

BRANCH_MAP: ROOT. Bound the large-prime reciprocal contribution uniformly over
all odd perfect numbers to exclude escape of the ordinary support beyond every
finite bound.

For a perfect number N a component of length divisible by three has its entire
quadratic divisor sum in N. Sieve by precisely the primes outside N and then
use the uniform cost of omitting the primes of N.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction Filter

/-- Prime bases whose actual component length is divisible by three. -/
@[expose] def lengthThreeComponents (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter fun x => 3 ∣ N.factorization x + 1

/-- The entire quadratic divisor sum of such a component divides N, including
all multiplicities. Its oddness removes the factor 2 from the perfectness equation. -/
theorem lengthThreeComponents_quadratic_dvd {N x : ℕ} (hN : N.Perfect)
    (hx : x∈lengthThreeComponents N) : x^2+x+1 ∣ N := by
  obtain ⟨hbase,hlen⟩ := mem_filter.mp hx
  have prime := Nat.prime_of_mem_primeFactors hbase
  have hpart : sigma 1 (x^N.factorization x) ∣ sigma 1 N := by
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hN.2.ne']
    exact dvd_prod_of_mem _ hbase
  have total := (IndexComponent.sigma_dvd_of_length_dvd (e:=2) prime hlen).trans hpart
  have eval : sigma 1 (x^2)=x^2+x+1 := by
    rw [sigma_one_apply_prime_pow prime]
    simp [sum_range_succ]
    ring
  have hsig : sigma 1 N=2*N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN
  rw [eval, hsig] at total
  have odd : Odd (x^2+x+1) := by
    rw [show x^2+x = x*(x+1) by ring]
    exact (Nat.even_mul_succ_self x).add_one
  exact odd.coprime_two_right.dvd_of_dvd_mul_left total

/-- Every omitted-divisor sieve over primes outside N accepts every one of its
length-three components. This includes component bases below the sieve cutoff. -/
theorem lengthThreeComponents_avoids {N x r : ℕ} (hN : N.Perfect)
    (hx : x∈lengthThreeComponents N) (hr : r.Prime) (outside : r∉N.primeFactors) :
    (x : ZMod r) ∉ brunBadResidues r := by
  have notdvd : ¬r∣N := fun d => outside (Nat.mem_primeFactors.mpr ⟨hr,d,hN.2.ne'⟩)
  have xdiv := Nat.dvd_of_mem_primeFactors (mem_filter.mp hx).1
  have gdiv := lengthThreeComponents_quadratic_dvd hN hx
  by_cases selected : r%105∈squareSieveResidues105
  · intro bad
    have zero : (x:ZMod r)*((x:ZMod r)^2+x+1)=0 := by
      simpa [brunBadResidues,hr,selected] using bad
    have div : r∣x*(x^2+x+1) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      exact zero
    rcases hr.dvd_mul.mp div with left | right
    · exact notdvd (left.trans xdiv)
    · exact notdvd (right.trans gdiv)
  · simpa [brunBadResidues,selected,ZMod.natCast_eq_zero_iff] using
      (show ¬r∣x from fun d => notdvd (d.trans xdiv))

/-- All such components are counted by the finite sieve with the prime
divisors of N omitted. -/
theorem lengthThreeComponents_finite_bound {N : ℕ} (hN : N.Perfect) (X : ℕ)
    {z k : ℕ} (hz : 1 ≤ z) (even : Even k) :
    let J := Nat.primesLE z \ N.primeFactors
    let g := brunLocalDensity brunBadResidues
    (((lengthThreeComponents N).filter (·<X)).card : ℝ) ≤
      (X:ℝ)*((∏ r∈J, (1-g r))+(∏ r∈J, (1+2*g r))/(2:ℝ)^(k+1)) + ((z:ℝ)^k)^2 := by
  let J := Nat.primesLE z \ N.primeFactors
  have sub : (lengthThreeComponents N).filter (·<X) ⊆ brunSurvivors J brunBadResidues X := by
    intro x hx
    obtain ⟨xm,lt⟩ := mem_filter.mp hx
    apply mem_filter.mpr
    exact ⟨mem_range.mpr lt, fun r hr => lengthThreeComponents_avoids hN xm
      (Nat.prime_of_mem_primesLE (mem_sdiff.mp hr).1) (mem_sdiff.mp hr).2⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans
    (brun_survivors_bound J brunBadResidues X (fun _ hr => Nat.prime_of_mem_primesLE
      (mem_sdiff.mp hr).1) hz (fun _ hr => Nat.le_of_mem_primesLE (mem_sdiff.mp hr).1) even)

/-- A single normalized dyadic count bound applies simultaneously to all perfect
numbers, including all choices of Euler component in the odd case. -/
theorem perfect_brun_dyadic_component_count :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m^17≤n → ∀ N : ℕ, N.Perfect →
      (((lengthThreeComponents N).filter (·<2^(n+1))).card : ℝ)/(2:ℝ)^n ≤ D/(m:ℝ)^18 := by
  obtain ⟨C,hC,products⟩ := brun_dyadic_product_bounds
  refine ⟨130*C+2, by positivity, ?_⟩
  filter_upwards [products,brun_eventually_pow_le_two_pow 18,brun_eventually_pow_le_two_pow 138,
    eventually_ge_atTop 8] with m prod h18 h138 hm
  intro n hn N hN
  let I := Nat.primesLE (2^(m^15))
  let J := I \ N.primeFactors
  let g := brunLocalDensity brunBadResidues
  let P := ∏ r∈J, (1-g r)
  let Q := ∏ r∈J, (1+2*g r)
  obtain ⟨hP,hQ⟩ := perfect_brun_omission_products hN (2^(m^15))
  have psmall : P ≤ 64*C/(m:ℝ)^18 := (hP.trans (mul_le_mul_of_nonneg_left prod.1 (by norm_num))).trans_eq (by ring)
  have qcap : Q ≤ C*(m:ℝ)^120 := hQ.trans prod.2
  have hmR : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have grow : (m:ℝ)^138 ≤ (2:ℝ)^(2*m+1) := h138.trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have qsmall : Q/(2:ℝ)^(2*m+1) ≤ C/(m:ℝ)^18 := by
    apply (div_le_div_of_nonneg_right qcap (by positivity : (0:ℝ) ≤ 2^(2*m+1))).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left grow hC.le
  have finite := lengthThreeComponents_finite_bound hN (2^(n+1))
    (z:=2^(m^15)) (Nat.one_le_pow _ _ (by decide)) (show Even (2*m) from ⟨m, two_mul m⟩)
  change (((lengthThreeComponents N).filter (·<2^(n+1))).card:ℝ) ≤
    ((2^(n+1):ℕ):ℝ)*(P+Q/(2:ℝ)^(2*m+1))+((((2^(m^15):ℕ):ℝ))^(2*m))^2 at finite
  push_cast at finite
  have err : ((((2:ℝ)^(m^15))^(2*m))^2)/(2:ℝ)^n ≤ 2/(m:ℝ)^18 := by
    apply (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0≤(2:ℝ)^(m^15)))
      (by positivity : (0:ℝ)≤2^n)).trans
    exact (brun_dyadic_rounding hm hn).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) h18)
  calc
    _ ≤ _ := div_le_div_of_nonneg_right finite (by positivity : (0:ℝ)≤2^n)
    _ = 2*(P+Q/(2:ℝ)^(2*m+1))+((((2:ℝ)^(m^15))^(2*m))^2)/(2:ℝ)^n := by
      rw [pow_succ (2:ℝ) n]
      field_simp
    _ ≤ 2*(64*C/(m:ℝ)^18+C/(m:ℝ)^18)+2/(m:ℝ)^18 :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add psmall qsmall) (by norm_num)) err
    _ = _ := by ring

end OddPerfect.FiveThirds
