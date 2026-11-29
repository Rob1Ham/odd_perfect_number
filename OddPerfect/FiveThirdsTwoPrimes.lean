module

public import OddPerfect.DeficientThreeExponent
public import OddPerfect.IndexSieveCore
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.PellMatiyasevic

/-!
# Components at abundancy 5/3 with two primes congruent to one modulo three

BRANCH_MAP: A1

Closure argument: Exclude every two-residue-prime competitor to the forced 13 and 61 components, subject only to an explicitly named external Diophantine classification if necessary.
-/

public section

namespace OddPerfect
open ArithmeticFunction Finset

private abbrev residuePrimes (d : ℕ) := d.primeFactors.filter (fun p => p % 3 = 1)

private theorem residue_pair {d p q : ℕ} (hc : (residuePrimes d).card ≤ 2)
    (hp : p ∈ residuePrimes d) (hq : q ∈ residuePrimes d) (hne : p ≠ q) :
    residuePrimes d = {p, q} := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hp hq
  · simpa [hne] using hc

private theorem component_dvd_balance {d p : ℕ} (hn : d ≠ 0)
    (hbal : 3 * sigma 1 d = 5 * d) (hp : p ∈ d.primeFactors) :
    sigma 1 (p ^ d.factorization p) ∣ 5 * d := by
  have hs : sigma 1 (p ^ d.factorization p) ∣ sigma 1 d := by
    rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hn]
    exact dvd_prod_of_mem _ hp
  exact hbal ▸ dvd_mul_of_dvd_right hs 3

private theorem short_component {d p : ℕ} (hn : d ≠ 0) (hbal : 3 * sigma 1 d = 5 * d)
    (hp : p ∈ d.primeFactors) (hlen : 3 ∣ d.factorization p + 1) :
    sigma 1 (p ^ 2) ∣ 5 * d :=
  (sigma_dvd_of_length_dvd (Nat.prime_of_mem_primeFactors hp) (by decide : 0 < 3) hlen).trans
    (component_dvd_balance hn hbal hp)

private theorem sigma_square_eq {r : ℕ} (hr : r.Prime) :
    sigma 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_apply_prime_pow hr]
  simp [sum_range_succ]
  omega

private theorem residue_of_dvd_geom {q r : ℕ} (hr : r.Prime) (hq : q.Prime)
    (h3 : q ≠ 3) (hG : q ∣ sigma 1 (r ^ 2)) : q % 3 = 1 ∧ q ≠ r := by
  let : Fact q.Prime := ⟨hq⟩
  rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff hr hq] at hG
  split_ifs at hG with h
  · exact (h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hG)).elim
  · have hord : orderOf (r : ZMod q) = 3 :=
      ((Nat.dvd_prime Nat.prime_three).mp hG).resolve_left (fun he => h (orderOf_eq_one_iff.mp he))
    have h0 : (r : ZMod q) ≠ 0 := by
      intro hz
      rw [hz, orderOf_zero] at hord
      contradiction
    have hd := ZMod.orderOf_dvd_card_sub_one h0
    rw [hord] at hd
    exact ⟨by have := hq.one_lt; omega, by rintro rfl; exact h0 (ZMod.natCast_self q)⟩

private theorem three_data {d : ℕ} (ho : Odd d) (hsq : IsSquare d)
    (hbal : 3 * sigma 1 d = 5 * d) (hc : (residuePrimes d).card ≤ 2) :
    d.factorization 3 = 2 ∧ 13 ∈ residuePrimes d ∧
      ∃ r ∈ residuePrimes d, 3 ∣ d.factorization r + 1 := by
  have h3d : 3 ∣ d :=
    (Nat.prime_three.dvd_mul.mp (show 3 ∣ 5 * d from hbal ▸ dvd_mul_right _ _)).resolve_left (by decide)
  obtain ⟨h3, h13⟩ := deficient_thirds_three_exponent_and_thirteen ho hsq h3d hbal hc
  have h9 := (Nat.prime_three.pow_dvd_iff_le_factorization ho.pos.ne').mpr h3.ge
  have hsig : 3 ∣ sigma 1 d := by
    change 9 ∣ d at h9
    omega
  obtain ⟨r, hr, _, _, _, hr1, _, hlen, _⟩ := fermat_order_pair_of_deficient_thirds
    ho hsq Nat.prime_three (by decide) (by decide : 3 - 1 = 2 ^ 1) hsig hbal
  exact ⟨h3, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h13, ho.pos.ne'⟩, by decide⟩,
    r, mem_filter.mpr ⟨hr, by have := (Nat.prime_of_mem_primeFactors hr).one_lt; omega⟩, hlen⟩

private theorem thirteen_source {d : ℕ} (ho : Odd d) (hsq : IsSquare d)
    (hbal : 3 * sigma 1 d = 5 * d) (hc : (residuePrimes d).card ≤ 2)
    (h13 : 13 ∈ residuePrimes d) (hlen : 3 ∣ d.factorization 13 + 1) :
    d.factorization 13 = 2 ∧ residuePrimes d = {13, 61} := by
  have hp13 : Nat.Prime 13 := by decide
  have hm13 := (mem_filter.mp h13).1
  have hs := short_component ho.pos.ne' hbal hm13 hlen
  rw [sigma_square_eq hp13] at hs
  have h61d := ((by decide : Nat.Prime 61).dvd_mul.mp
    ((show 61 ∣ 13 ^ 2 + 13 + 1 by decide).trans hs)).resolve_left (by decide)
  have h61 : 61 ∈ residuePrimes d :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h61d, ho.pos.ne'⟩, by decide⟩
  have hpair := residue_pair hc h13 h61 (by decide)
  have he := Nat.isSquare_iff_even_factorization.mp hsq 13 hp13
  have hpos := hp13.factorization_pos_of_dvd ho.pos.ne' (Nat.dvd_of_mem_primeFactors hm13)
  have hout : sigma 1 (13 ^ d.factorization 13) ∣ 5 ^ 1 * d := by
    simpa using component_dvd_balance ho.pos.ne' hbal hm13
  obtain ⟨r, hr, hrp, hord, hpred⟩ := component_length_is_order_at_index_or_euler
    hp13 (by decide) (by decide : Nat.Prime 5) he hpos ho.pos.ne' hout
  have hres : r % 3 = 1 := by have := hlen.trans hpred; have := hrp.one_lt; omega
  have hrne : r ≠ 5 := by omega
  have hrm : r ∈ residuePrimes d := mem_filter.mpr ⟨(mem_insert.mp hr).resolve_left hrne, hres⟩
  rw [hpair] at hrm
  rcases (show r = 13 ∨ r = 61 by simpa using hrm) with rfl | rfl
  · let : Fact (Nat.Prime 13) := ⟨hp13⟩
    rw [ZMod.natCast_self, orderOf_zero] at hord
    omega
  · have h3ord : orderOf ((13 : ℕ) : ZMod 61) ∣ 3 := orderOf_dvd_of_pow_eq_one (by decide)
    rw [hord] at h3ord
    exact ⟨by have := Nat.le_of_dvd (by decide : 0 < 3) h3ord; omega, hpair⟩

/-- If 61 divides the candidate, a third residue prime would be needed for 61 to supply three.
The component of 13 must supply it and consequently has length three. -/
theorem five_thirds_components_of_sixty_one {d : ℕ} (ho : Odd d) (hsq : IsSquare d)
    (hbal : 3 * sigma 1 d = 5 * d) (hc : (d.primeFactors.filter (fun p => p % 3 = 1)).card ≤ 2)
    (h61 : 61 ∣ d) :
    d.factorization 3 = 2 ∧ d.factorization 13 = 2 ∧
    d.primeFactors.filter (fun p => p % 3 = 1) = {13, 61} := by
  obtain ⟨h3, h13, r, hr, hlen⟩ := three_data ho hsq hbal hc
  have hm61 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 61), h61, ho.pos.ne'⟩
  have hpair := residue_pair hc h13 (show 61 ∈ residuePrimes d from
    mem_filter.mpr ⟨hm61, by decide⟩) (by decide)
  rw [hpair] at hr
  rcases (show r = 13 ∨ r = 61 by simpa using hr) with rfl | rfl
  · exact ⟨h3, thirteen_source ho hsq hbal hc h13 hlen⟩
  · have hs := short_component ho.pos.ne' hbal hm61 hlen
    rw [sigma_square_eq (by decide)] at hs
    have h97d := ((by decide : Nat.Prime 97).dvd_mul.mp
      ((show 97 ∣ 61 ^ 2 + 61 + 1 by decide).trans hs)).resolve_left (by decide)
    have h97 : 97 ∈ residuePrimes d :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h97d, ho.pos.ne'⟩, by decide⟩
    rw [hpair] at h97
    norm_num at h97

private theorem other_source {d r : ℕ} (ho : Odd d) (hbal : 3 * sigma 1 d = 5 * d)
    (hc : (residuePrimes d).card ≤ 2) (h13 : 13 ∈ residuePrimes d) (hrm : r ∈ residuePrimes d)
    (hne : r ≠ 13) (hlen : 3 ∣ d.factorization r + 1) : ∃ j : ℕ, r ^ 2 + r + 1 = 3 * 13 ^ j := by
  obtain ⟨hrd, hr1⟩ := mem_filter.mp hrm
  have hr := Nat.prime_of_mem_primeFactors hrd
  have hpair := residue_pair hc h13 hrm hne.symm
  have hs := short_component ho.pos.ne' hbal hrd hlen
  have hG : 3 ∣ r ^ 2 + r + 1 := by
    obtain ⟨a, ha⟩ : 3 ∣ r - 1 := by have := hr.one_lt; omega
    have he : r = 3 * a + 1 := by have := hr.one_lt; omega
    rw [he]
    exact ⟨3 * a ^ 2 + 3 * a + 1, by ring⟩
  have hgeom : ∑ i ∈ range 3, r ^ i = r ^ 2 + r + 1 := by simp [sum_range_succ]; omega
  have hnine := not_sq_dvd_geom_sum Nat.prime_three (by decide) (hgeom ▸ hG)
  rw [hgeom] at hnine
  obtain ⟨u, hu⟩ := hG
  have h3u : ¬ 3 ∣ u := by
    intro h
    apply hnine
    rw [hu, pow_two]
    exact Nat.mul_dvd_mul_left 3 h
  have hu0 : u ≠ 0 := by omega
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (p := 13) hu0 (fun {q} hq hqu => by
    have hq3 : q ≠ 3 := by rintro rfl; exact h3u hqu
    have hqG : q ∣ sigma 1 (r ^ 2) := by
      rw [sigma_square_eq hr, hu]
      exact dvd_mul_of_dvd_right hqu 3
    obtain ⟨hq1, hqr⟩ := residue_of_dvd_geom hr hq hq3 hqG
    have hqd := (hq.dvd_mul.mp (hqG.trans hs)).resolve_left (fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h
      omega)
    have hqm : q ∈ residuePrimes d :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqd, ho.pos.ne'⟩, hq1⟩
    rw [hpair] at hqm
    exact (show q = 13 ∨ q = r by simpa using hqm).resolve_right hqr)
  exact ⟨u.primeFactorsList.length, hu.trans (congrArg (3 * ·) hpow)⟩

/-- A candidate with two residue primes either has the stated exact components, or one of
its prime divisors solves a restricted instance of the Nagell equation. -/
theorem five_thirds_components_or_nagell {d : ℕ} (ho : Odd d) (hsq : IsSquare d)
    (hbal : 3 * sigma 1 d = 5 * d) (hc : (d.primeFactors.filter (fun p => p % 3 = 1)).card ≤ 2) :
    (d.factorization 3 = 2 ∧ d.factorization 13 = 2 ∧
      d.primeFactors.filter (fun p => p % 3 = 1) = {13, 61}) ∨
      ∃ r ∈ d.primeFactors, r ≠ 13 ∧ r % 3 = 1 ∧ 3 ∣ d.factorization r + 1 ∧
        ∃ j : ℕ, r ^ 2 + r + 1 = 3 * 13 ^ j := by
  obtain ⟨h3, h13, r, hr, hlen⟩ := three_data ho hsq hbal hc
  by_cases he : r = 13
  · subst r
    exact .inl ⟨h3, thirteen_source ho hsq hbal hc h13 hlen⟩
  · exact .inr ⟨r, (mem_filter.mp hr).1, he, (mem_filter.mp hr).2, hlen,
      other_source ho hbal hc h13 hr he hlen⟩

/-- The prime-base case of the fixed Nagell equation arising from a second source. -/
def FiveThirdsNagellThirteen : Prop :=
  ∀ r j : ℕ, r.Prime → r ^ 2 + r + 1 ≠ 3 * 13 ^ j

/-- Conditional on the indicated Nagell instance, the only two residue primes are 13 and 61,
and the 3-component and 13-component have exact exponent two. -/
theorem five_thirds_components_of_nagell (hNagell : FiveThirdsNagellThirteen) {d : ℕ}
    (ho : Odd d) (hsq : IsSquare d) (hbal : 3 * sigma 1 d = 5 * d)
    (hc : (d.primeFactors.filter (fun p => p % 3 = 1)).card ≤ 2) :
    d.factorization 3 = 2 ∧ d.factorization 13 = 2 ∧
      d.primeFactors.filter (fun p => p % 3 = 1) = {13, 61} := by
  rcases five_thirds_components_or_nagell ho hsq hbal hc with h | ⟨r, hr, _, _, _, j, hj⟩
  · exact h
  · exact (hNagell _ j (Nat.prime_of_mem_primeFactors hr) hj).elim

private theorem pell_thirteen_power {k Y : ℕ}
    (hk : 0 < k) (he : (2 * 13 ^ k) ^ 2 = 3 * Y ^ 2 + 1) : k = 1 := by
  let a1 : 1 < (2 : ℕ) := by decide
  let X := Pell.xn a1
  let Z := Pell.yn a1
  obtain ⟨n, hn, _⟩ := Pell.eq_pell a1 (x := 2 * 13 ^ k) (y := Y) (by
    change (2 * 13 ^ k) * (2 * 13 ^ k) - 3 * Y * Y = 1
    have : (2 * 13 ^ k) * (2 * 13 ^ k) = 3 * Y * Y + 1 := by nlinarith only [he]
    omega)
  change 2 * 13 ^ k = X n at hn
  have h26 : 26 ∣ X n := hn ▸ Nat.mul_dvd_mul_left 2 (dvd_pow_self 13 hk.ne')
  have hmod : X n ≡ X 3 [MOD X 3] := by
    change X n % 26 = 26 % 26
    omega
  have hidx := Pell.modEq_of_xn_modEq a1 (i := 3) (j := n) (n := 3) (by decide) le_rfl hmod
  obtain ⟨m, hm⟩ : 3 ∣ n := by
    change n % 12 = 3 % 12 ∨ (n + 3) % 12 = 0 % 12 at hidx
    omega
  have hmpos : 0 < m := by
    by_contra! hm0
    have hn0 : n = 0 := by omega
    rw [hn0] at h26
    exact (by decide : ¬ 26 ∣ 1) h26
  have hxpos : 2 ≤ X m := by have h := Pell.n_lt_xn a1 m; change m < X m at h; omega
  let Q := (X m) ^ 2 + 9 * (Z m) ^ 2
  have htriple : X n = X m * Q := by
    rw [show n = m + m + m by omega]
    change Pell.xn a1 (m + m + m) = _
    rw [Pell.xn_add, Pell.xn_add, Pell.yn_add]
    change (_ * _ + 3 * _ * _) * _ + 3 * (_ * _ + _ * _) * _ = _
    dsimp only [Q, X, Z]
    ring
  have hnorm := Pell.pell_eq a1 m
  change X m * X m - 3 * Z m * Z m = 1 at hnorm
  have hnorm' : X m * X m = 3 * Z m * Z m + 1 := by omega
  have hQ : Q + 3 = 4 * (X m) ^ 2 := by dsimp [Q]; nlinarith only [hnorm']
  have hQgt : 1 < Q := by nlinarith [Nat.mul_self_le_mul_self hxpos]
  have hQdvd : Q ∣ 2 * 13 ^ k := hn ▸ htriple ▸ dvd_mul_left _ _
  have hp := Nat.minFac_prime hQgt.ne'
  have hd := Nat.minFac_dvd Q
  have h13Q : 13 ∣ Q := by
    rcases hp.dvd_mul.mp (hd.trans hQdvd) with htwo | hpower
    · have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp htwo
      rw [h2] at hd
      omega
    · have h13 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp
        (hp.dvd_of_dvd_pow hpower)
      simpa [h13] using hd
  have h13x : ¬ 13 ∣ X m := by
    intro hd
    have h := dvd_mul_of_dvd_right (hd.trans (dvd_pow_self (X m) (by decide : 2 ≠ 0))) 4
    omega
  have hxdvd : X m ∣ 2 * 13 ^ k := hn ▸ htriple ▸ dvd_mul_right _ _
  have hxdvd2 : X m ∣ 2 :=
    (((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr h13x).symm.pow_right k).dvd_of_dvd_mul_right hxdvd
  have hx2 : X m = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) hxdvd2; omega
  rw [hx2] at hQ htriple
  have hpow : 13 ^ k = 13 ^ 1 := by omega
  exact Nat.pow_right_injective (by decide : 2 ≤ 13) hpow

/-- All natural solutions of the fixed Nagell equation. For even exponent the real coordinate
of a solution of the Pell equation is twice a power of 13. Its divisibility by 26 forces
an index divisible by three, where the tripling formula splits off a factor coprime to 13. -/
theorem five_thirds_thirteen_solutions {r j : ℕ} (h : r ^ 2 + r + 1 = 3 * 13 ^ j) :
    (r = 1 ∧ j = 0) ∨ (r = 22 ∧ j = 2) := by
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hj : j = 2 * k := by omega
    rw [hj, mul_comm 2 k, pow_mul] at h
    by_cases hk0 : k = 0
    · subst k
      norm_num at h
      exact .inl ⟨by nlinarith, by omega⟩
    have h3 : 3 ∣ (2 * r + 1) ^ 2 := ⟨4 * (13 ^ k) ^ 2 - 1, by
      have ht : 1 ≤ 4 * (13 ^ k) ^ 2 := by
        have : 0 < 4 * (13 ^ k) ^ 2 := by positivity
        omega
      have hs := Nat.sub_add_cancel ht
      nlinarith only [hs, h]⟩
    obtain ⟨Y, hY⟩ := Nat.prime_three.dvd_of_dvd_pow h3
    have he : (2 * 13 ^ k) ^ 2 = 3 * Y ^ 2 + 1 := by
      have ht := congrArg (· ^ 2) hY
      nlinarith only [h, ht]
    have hk1 := pell_thirteen_power (Nat.pos_of_ne_zero hk0) he
    rw [hk1] at h
    norm_num at h
    exact .inr ⟨by
      by_cases hr : r ≤ 21
      · nlinarith [Nat.mul_self_le_mul_self hr]
      by_contra! hr22
      have h23 : 23 ≤ r := by omega
      nlinarith [Nat.mul_self_le_mul_self h23], by omega⟩
  · have hj : j = 2 * k + 1 := by omega
    have hz : (r : ZMod 7) ^ 2 + r + 1 = 3 * (13 : ZMod 7) ^ j := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → ZMod 7) h
    rw [hj, pow_succ (13 : ZMod 7) (2 * k), pow_mul,
      show (13 : ZMod 7) ^ 2 = 1 by decide, one_pow, one_mul] at hz
    exact (show ∀ z : ZMod 7, z ^ 2 + z + 1 ≠ 3 * 13 by decide) _ hz |>.elim

/-- The fixed Diophantine input follows from the natural solution classification. -/
theorem five_thirds_nagell_thirteen : FiveThirdsNagellThirteen := by
  intro r j hr hj
  rcases five_thirds_thirteen_solutions hj with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Nat.not_prime_one hr
  · exact (by decide : ¬ Nat.Prime 22) hr

/-- An odd square of abundancy 5/3 with at most two prime factors congruent to 1 modulo 3
has exact 3- and 13-components of exponent two, and its residue primes are 13 and 61. -/
theorem five_thirds_two_prime_components {d : ℕ} (ho : Odd d) (hsq : IsSquare d)
    (hbal : 3 * sigma 1 d = 5 * d) (hc : (d.primeFactors.filter (fun p => p % 3 = 1)).card ≤ 2) :
    d.factorization 3 = 2 ∧ d.factorization 13 = 2 ∧
      d.primeFactors.filter (fun p => p % 3 = 1) = {13, 61} :=
  five_thirds_components_of_nagell five_thirds_nagell_thirteen ho hsq hbal hc

end OddPerfect
