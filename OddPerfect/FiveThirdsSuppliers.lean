module

public import OddPerfect.FiveThirdsCofactor
public import OddPerfect.ReciprocalValuation
import OddPerfect.IndexSieveCore
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime-power suppliers in Cohen's first cofactor equation

BRANCH_MAP: A1

Closure: Exclude forced and shared supplier classes by showing a forbidden prime divides the remaining cofactor.

The coefficients come from fixing the components 5, 3², 13² and 61⁴.
The residue hypothesis used for the supplier exclusions describes the subfamily
in which 13 and 61 are the only prime factors congruent to one modulo three.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- Cohen's cofactor equation after removing the fixed prime powers. -/
abbrev ResidualBalance (u : ℕ) : Prop := 131 * 21491 * sigma 1 u = 13 * 61^3 * u

private theorem transfer {p u : ℕ} (hp : p.Prime) (h : ResidualBalance u)
    (hc : ¬p ∣ 13 * 61^3) (hd : p ∣ 131 * 21491 * sigma 1 u) : p ∣ u :=
  (hp.dvd_mul.mp (h ▸ hd)).resolve_left hc

private theorem residual_valuation {u q : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hqA : ¬q ∣ 131 * 21491) (hqu : ¬q ∣ u) :
    (sigma 1 u).factorization q = (13 * 61^3 : ℕ).factorization q := by
  have hv := congrArg (fun x : ℕ => x.factorization q) h
  change (131 * 21491 * sigma 1 u).factorization q = (13 * 61^3 * u).factorization q at hv
  rwa [Nat.factorization_mul (by decide) (sigma_pos 1 _ hu).ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hqA, zero_add, Nat.factorization_mul (by decide) hu,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqu, add_zero] at hv

/-- Exactly one copy of thirteen and three copies of sixty-one must be supplied. -/
theorem residual_supply_valuations {u : ℕ} (hu : u ≠ 0) (h13 : ¬13 ∣ u) (h61 : ¬61 ∣ u)
    (h : ResidualBalance u) :
    (sigma 1 u).factorization 13 = 1 ∧ (sigma 1 u).factorization 61 = 3 := by
  have hp13 : Nat.Prime 13 := by decide
  have hp61 : Nat.Prime 61 := by decide
  have hpow : (61 : ℕ)^3 ≠ 0 := by decide
  constructor
  · rw [residual_valuation hu h (by decide) h13, Nat.factorization_mul hp13.ne_zero hpow,
      Finsupp.add_apply, hp13.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬13 ∣ 61^3), add_zero]
  · rw [residual_valuation hu h (by decide) h61, Nat.factorization_mul hp13.ne_zero hpow,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬61 ∣ 13),
      zero_add, hp61.factorization_pow, Finsupp.single_eq_same]

private theorem component_dvd {p u : ℕ} (hu : u ≠ 0) (hp : p ∈ u.primeFactors) :
    sigma 1 (p ^ u.factorization p) ∣ sigma 1 u := by
  rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu]
  exact dvd_prod_of_mem _ hp

private theorem forbidden_one_mod_three {q u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hres : ∀ p ∈ u.primeFactors, p % 3 = 2) (hq : q.Prime) (hq3 : q % 3 = 1)
    (hqB : ¬q ∣ 13 * 61^3) : ¬q ∣ sigma 1 u := by
  intro hd
  have hqu := transfer hq h hqB (dvd_mul_of_dvd_right hd _)
  have hq2 := hres q (Nat.mem_primeFactors.mpr ⟨hq, hqu, hu⟩)
  omega

/-- A residual component cannot introduce a prime one modulo three outside
the numerator of the residual balance. -/
theorem residual_forbids_component_divisor {p q u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hres : ∀ r ∈ u.primeFactors, r % 3 = 2) (hp : p ∈ u.primeFactors)
    (hq : q.Prime) (hq3 : q % 3 = 1) (hqB : ¬q ∣ 13 * 61^3) :
    ¬q ∣ sigma 1 (p ^ u.factorization p) :=
  fun hd => forbidden_one_mod_three hu h hres hq hq3 hqB (hd.trans (component_dvd hu hp))

/-- The residual ratio is below 6/5, which rules out an output of five. -/
theorem residual_five_not_dvd_sigma {u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u) :
    ¬5 ∣ sigma 1 u := by
  intro hd
  have h5u : 5 ∣ u := transfer (by decide) h (by decide) (dvd_mul_of_dvd_right hd _)
  have hi : u.abundancyIndex = (13 * 61^3 : ℚ) / (131 * 21491) := by
    rw [Nat.abundancyIndex, ← sigma_one_apply, div_eq_div_iff (by positivity) (by norm_num)]
    exact_mod_cast (show sigma 1 u * (131 * 21491) = 13 * 61^3 * u by
      rw [Nat.mul_comm (sigma 1 u)]
      exact h)
  have hmono := Nat.abundancyIndex_le_of_dvd hu h5u
  rw [hi] at hmono
  have h5 : (5 : ℕ).abundancyIndex = 6/5 := by
    have hs5 : sigma 1 (5^1) = 6 := by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide
    rw [pow_one] at hs5
    rw [Nat.abundancyIndex, ← sigma_one_apply, hs5]
    norm_num
  rw [h5] at hmono
  norm_num at hmono

private theorem three_dvd_supplier_length {r q e k : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hne : (r : ZMod q) ≠ 1) (hpow : (r : ZMod q) ^ (3 * k) = 1)
    (hnot : (r : ZMod q) ^ k ≠ 1) (hs : q ∣ sigma 1 (r^e)) : 3 ∣ e + 1 := by
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hr hq, ite_eq_right hne] at hs
  by_contra hno
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr (fun hh => hno (hh.trans hs))).symm
  exact hnot (orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one hpow)))

/-- The forced primes are spectators at both 13 and 61. A return from 131
would introduce 79 or 5. Either return from 21491 would introduce 421. -/
theorem residual_forced_nonsuppliers {u : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (hres : ∀ p ∈ u.primeFactors, p % 3 = 2) :
    (¬13 ∣ sigma 1 (131 ^ u.factorization 131)) ∧
    (¬61 ∣ sigma 1 (131 ^ u.factorization 131)) ∧
    (¬13 ∣ sigma 1 (21491 ^ u.factorization 21491)) ∧
    (¬61 ∣ sigma 1 (21491 ^ u.factorization 21491)) := by
  have hp : Nat.Prime 131 := by norm_num
  have hr : Nat.Prime 21491 := by norm_num
  have h13 : Nat.Prime 13 := by decide
  have h61 : Nat.Prime 61 := by decide
  obtain ⟨hpu, hru⟩ := FiveThirdsCofactor.residual_forced_primes h
  have hpc := component_dvd hu (Nat.mem_primeFactors.mpr ⟨hp,hpu,hu⟩)
  have hrc := component_dvd hu (Nat.mem_primeFactors.mpr ⟨hr,hru,hu⟩)
  have no3 : ¬3 ∣ u.factorization 21491 + 1 := by
    intro hlen
    have h421 : 421 ∣ sigma 1 (21491^(3-1)) := by rw [sigma_one_apply_prime_pow hr]; decide
    exact forbidden_one_mod_three hu h hres (by norm_num) (by decide) (by decide)
      (h421.trans ((sigma_dvd_of_length_dvd hr (by decide) hlen).trans hrc))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp h13,
      ite_eq_left (by decide : ((131:ℕ) : ZMod 13) = 1)] at hs
    have h79 : 79 ∣ sigma 1 (131^(13-1)) := by rw [sigma_one_apply_prime_pow hp]; decide
    exact forbidden_one_mod_three hu h hres (by norm_num) (by decide) (by decide)
      (h79.trans ((sigma_dvd_of_length_dvd hp (by decide) hs).trans hpc))
  · intro hs
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp h61,
      ite_eq_right (by decide : ((131:ℕ) : ZMod 61) ≠ 1)] at hs
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hord : orderOf ((131:ℕ) : ZMod 61) = 5 := orderOf_eq_prime (by decide) (by decide)
    rw [hord] at hs
    have h5 : 5 ∣ sigma 1 (131 ^ u.factorization 131) := by
      rwa [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hp (by decide : Nat.Prime 5),
        ite_eq_left (by decide : ((131:ℕ) : ZMod 5) = 1)]
    exact residual_five_not_dvd_sigma hu h (h5.trans hpc)
  · exact fun hs => no3 (three_dvd_supplier_length (k := 4) hr h13 (by decide) (by decide) (by decide) hs)
  · exact fun hs => no3 (three_dvd_supplier_length (k := 10) hr h61 (by decide) (by decide) (by decide) hs)

private theorem exists_supplier {q u : ℕ} (hq : q.Prime) (hu : u ≠ 0)
    (hd : q ∣ sigma 1 u) : ∃ p ∈ u.primeFactors, q ∣ sigma 1 (p ^ u.factorization p) := by
  rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu] at hd
  exact (hq.prime.dvd_finsetProd_iff _).mp hd

private theorem unique_supplier {q u p t : ℕ} (hq : q.Prime) (hu : u ≠ 0)
    (hv : (sigma 1 u).factorization q = 1) (hp : p ∈ u.primeFactors) (ht : t ∈ u.primeFactors)
    (hps : q ∣ sigma 1 (p ^ u.factorization p)) (hts : q ∣ sigma 1 (t ^ u.factorization t)) :
    t = p := by
  by_contra hne
  let v (r : ℕ) := (sigma 1 (r ^ u.factorization r)).factorization q
  have hpos (r : ℕ) (hr : r ∈ u.primeFactors) : sigma 1 (r ^ u.factorization r) ≠ 0 :=
    (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)).ne'
  have hsum : ∑ r ∈ u.primeFactors, v r = 1 := by
    rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu] at hv
    change (∏ r ∈ u.primeFactors, sigma 1 (r ^ u.factorization r)).factorization q = 1 at hv
    rwa [Nat.factorization_prod_apply hpos] at hv
  have hsub : ({t,p} : Finset ℕ) ⊆ u.primeFactors := by
    intro x hx
    rcases (show x = t ∨ x = p by simpa only [mem_insert, mem_singleton] using hx) with rfl | rfl
    · exact ht
    · exact hp
  have hpair : ∑ r ∈ ({t,p} : Finset ℕ), v r ≤ ∑ r ∈ u.primeFactors, v r := sum_le_sum_of_subset hsub
  simp [hne, hsum] at hpair
  have htv : 1 ≤ v t := (hq.dvd_iff_one_le_factorization (hpos t ht)).mp hts
  have hpv : 1 ≤ v p := (hq.dvd_iff_one_le_factorization (hpos p hp)).mp hps
  omega

/-- Exactly one prime-power component of the cofactor supplies 13. At least
one supplies 61. Both witnesses lie outside the forced set {131, 21491};
the two witnesses may coincide. -/
theorem residual_external_suppliers {u : ℕ} (hu : u ≠ 0) (h13 : ¬13 ∣ u) (h61 : ¬61 ∣ u)
    (h : ResidualBalance u) (hres : ∀ p ∈ u.primeFactors, p % 3 = 2) :
    (∃! p, p ∈ u.primeFactors ∧ p ≠ 131 ∧ p ≠ 21491 ∧ 13 ∣ sigma 1 (p ^ u.factorization p)) ∧
     ∃ t ∈ u.primeFactors, t ≠ 131 ∧ t ≠ 21491 ∧ 61 ∣ sigma 1 (t ^ u.factorization t) := by
  obtain ⟨hv13,hv61⟩ := residual_supply_valuations hu h13 h61 h
  obtain ⟨hpa,hpb,hra,hrb⟩ := residual_forced_nonsuppliers hu h hres
  have hp13 : Nat.Prime 13 := by decide
  have hp61 : Nat.Prime 61 := by decide
  have hs := (sigma_pos 1 _ hu).ne'
  obtain ⟨p,hp,hd⟩ := exists_supplier hp13 hu ((hp13.dvd_iff_one_le_factorization hs).mpr (by omega))
  obtain ⟨t,ht,he⟩ := exists_supplier hp61 hu ((hp61.dvd_iff_one_le_factorization hs).mpr (by omega))
  refine ⟨⟨p, ⟨hp, ?_, ?_, hd⟩, ?_⟩, t, ht, ?_, ?_, he⟩
  · rintro rfl; exact hpa hd
  · rintro rfl; exact hra hd
  · rintro q ⟨hq, _, _, hq13⟩
    exact unique_supplier hp13 hu hv13 hp hq hd hq13
  · rintro rfl; exact hpb he
  · rintro rfl; exact hrb he

end OddPerfect.FiveThirds
