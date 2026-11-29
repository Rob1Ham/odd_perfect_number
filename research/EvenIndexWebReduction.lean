import OddPerfect.QuadrupleRepunitObstruction
import OddPerfect.EvenIndexRadical
import OddPerfect.GeometricSquareClass

/-!
BRANCH_MAP: IQ_PRIME_POWER_EVEN

Closure: an actual single-copy t ≥ 5 and a second nonlinear r at the same prime
length n force t^(n−1) < p < 4^(n−1), excluding the even prime-power
component-index slice on the explicit Bugeaud–Mignotte–Roy premise.
-/
namespace OddPerfect.EvenIndexWeb
open ArithmeticFunction Finset

/-- The odd-prime-base specialization of Theorem 1 of Bugeaud, Mignotte
and Roy, Pacific Journal of Mathematics 193 (2000), 257–268.
The exceptional base 18 cannot be an odd prime. -/
def BMRPrimeBase : Prop :=
  ∀ {r n p β : ℕ}, r.Prime → 2 < r → 2 < n → p.Prime → 1 < β →
    geometricBlock r n = p^β → (p : ZMod r) ≠ 1

private theorem repeated_length {p : ℕ} (S : Finset ℕ) (n : ℕ → ℕ)
    (hn : ∀ r ∈ S, (n r).Prime)
    (ho : ∀ r ∈ S, orderOf (r : ZMod p) = n r)
    (hprod : ∏ r ∈ S, (r : ZMod p) = 1) {t : ℕ} (ht : t ∈ S) :
    ∃ r ∈ S, r ≠ t ∧ n r = n t := by
  let T := S.erase t
  let M := T.prod n
  have htail : (∏ r ∈ T, (r : ZMod p))^M = 1 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro r hr
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem n hr
    change (r : ZMod p) ^ T.prod n = 1
    rw [hk, ← ho r (Finset.mem_of_mem_erase hr), pow_mul, pow_orderOf_eq_one, one_pow]
  have hpair : (t : ZMod p) * (∏ r ∈ T, (r : ZMod p)) = 1 :=
    (Finset.mul_prod_erase S (fun r : ℕ => (r : ZMod p)) ht).trans hprod
  have htp := congrArg (fun x : ZMod p => x^M) hpair
  simp only [mul_pow, htail, mul_one, one_pow] at htp
  have hd : n t ∣ T.prod n := ho t ht ▸ orderOf_dvd_of_pow_eq_one htp
  obtain ⟨r,hr,hrd⟩ := ((hn t ht).prime.dvd_finsetProd_iff n).mp hd
  obtain ⟨hne,hrS⟩ := Finset.mem_erase.mp hr
  exact ⟨r, hrS, hne, ((Nat.prime_dvd_prime_iff_eq (hn t ht) (hn r hrS)).mp hrd).symm⟩

private theorem block_strict_mono {n : ℕ} (hn : 1 < n) :
    StrictMono (fun a : ℕ => geometricBlock a n) := by
  intro a b hab
  exact Finset.sum_lt_sum (fun _ _ => Nat.pow_le_pow_left hab.le _)
    ⟨1, Finset.mem_range.mpr hn, by simpa using hab⟩

private theorem block_upper (r e : ℕ) : geometricBlock r (e+1) ≤ (r+1)^e := by
  induction e with
  | zero => simp [geometricBlock]
  | succ e ih =>
    change (∑ j ∈ range (e+1+1), r^j) ≤ (r+1)^(e+1)
    rw [Finset.sum_range_succ, pow_succ (r+1), pow_succ r]
    change geometricBlock r (e+1) + r^e*r ≤ (r+1)^e*(r+1)
    have h := Nat.mul_le_mul_right r (Nat.pow_le_pow_left (Nat.le_succ r) e)
    calc
      _ ≤ (r+1)^e + (r+1)^e*r := Nat.add_le_add ih h
      _ = _ := by ring

private theorem split_impossible (bmr : BMRPrimeBase) {q p s u : ℕ}
    (hp : p.Prime) (hpo : Odd p) (hs : Odd s) (hu : 0 < u)
    (hσq : sigma 1 (p^(2*u))=q) (hplus : q+1=2*s^2)
    (hσs : sigma 1 (s^2)=p^(2*u)) : False := by
  classical
  let n (r : ℕ) := 2*s.factorization r+1
  let v (r : ℕ) := (sigma 1 (r^(2*s.factorization r))).factorization p
  let S₁ := s.primeFactors.filter (v · = 1)
  have hcard : 4 ≤ S₁.card := even_index_four_le_S1_card hp hpo hs hu hσq hplus hσs
  obtain ⟨t,ht,ht5⟩ : ∃ t ∈ S₁, 5 ≤ t := by
    by_contra! h
    have hsub : S₁ ⊆ Finset.Icc 2 4 := by
      intro x hx
      have hxS : x ∈ s.primeFactors := (Finset.mem_filter.mp hx).1
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hxS).two_le, by have := h x hx; omega⟩
    have hle := Finset.card_le_card hsub
    have hsmall : (Finset.Icc 2 4 : Finset ℕ).card = 3 := by decide
    omega
  obtain ⟨htS,hvt⟩ := Finset.mem_filter.mp ht
  have hsourced (r : ℕ) (hr : r∈s.primeFactors) :=
    even_index_cofactor_component_order_dvd_pred hp hpo hs hσq hplus hσs hr
  have hprod : ∏ r ∈ s.primeFactors, (r : ZMod p) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (even_index_radical_mod_index_prime hp hpo hs hσq hplus hσs)
    simpa using h
  obtain ⟨r,hr,hrt,hnrt⟩ := repeated_length s.primeFactors n
    (fun x hx => (hsourced x hx).1) (fun x hx => (hsourced x hx).2.2.1) hprod htS
  have hparts := (even_index_source_valuation_budget hp hs hσq hplus hσs).2
  have hblock (x : ℕ) (hx : x∈s.primeFactors) : geometricBlock x (n x) = p^(v x) := by
    have h := (hparts x hx).2
    change sigma 1 (x^(2*s.factorization x)) = p^(v x) at h
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hx)] at h
    exact h
  have hgt : 2 < n t := by
    have h := (Nat.prime_of_mem_primeFactors htS).factorization_pos_of_dvd hs.pos.ne'
      (Nat.dvd_of_mem_primeFactors htS)
    dsimp [n]
    omega
  have htblock := hblock t htS
  rw [show v t = 1 from hvt, pow_one] at htblock
  have hrblock := hblock r hr
  rw [hnrt] at hrblock
  have hβ : 1 < v r := by
    have hpos : 0 < v r := (hparts r hr).1.pos
    by_contra! h
    have hv : v r = 1 := by omega
    rw [hv, pow_one] at hrblock
    exact hrt ((block_strict_mono (by omega : 1 < n t)).injective (hrblock.trans htblock.symm))
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrs := Nat.dvd_of_mem_primeFactors hr
  have hro := hs.of_dvd_nat hrs
  have hrg : 2 < r := by have := hrp.two_le; obtain ⟨k,hk⟩ := hro; omega
  have hx := bmr hrp hrg hgt hp hβ hrblock
  obtain ⟨hpow,hrel,_⟩ := even_index_source_root_equations hp hrp hrs hσq hplus (hparts r hr).2
  have hd := prime_dvd_returnDeterminant hrp (hparts r hr).1.pos hx hpow hrel
  have hsize : r ≤ 4^(v r-1) :=
    (Nat.le_of_dvd (returnDeterminant_pos _ _) hd).trans (returnDeterminant_le_four_pow_pred _ _)
  let e := 2*s.factorization t
  have he : 0 < e := by change 2 < e+1 at hgt; omega
  have hLower : t^e < p := by
    rw [← htblock]
    change t^e < ∑ j ∈ range (e+1), t^j
    rw [Finset.sum_range_succ]
    have h₀ : 1 ≤ ∑ j ∈ range e, t^j := by
      simpa only [pow_zero] using
        (Finset.single_le_sum (f := fun j => t^j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr he))
    omega
  have hfour : r+1 < 4^(v r) := by
    have hpow4 : 4^(v r) = 4^(v r-1)*4 := by
      conv_lhs => rw [show v r = v r - 1 + 1 by omega, pow_succ]
    have hpos : 0 < (4:ℕ)^(v r-1) := by positivity
    omega
  have hUpperPower : p^(v r) < (4^e)^(v r) := calc
    _ = geometricBlock r (e+1) := hrblock.symm
    _ ≤ (r+1)^e := block_upper r e
    _ < (4^(v r))^e := Nat.pow_lt_pow_left hfour he.ne'
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm (v r) e]
  have hUpper : p < 4^e := by
    by_contra! h
    exact hUpperPower.not_ge (Nat.pow_le_pow_left h _)
  exact (Nat.pow_lt_pow_left (by omega : 4 < t) he.ne').not_ge (hLower.le.trans hUpper.le)

/-- Every exact component of an odd perfect number excludes an even
prime-power component index on the explicit BMR theorem specialization. -/
theorem no_even_prime_power_component (bmr : BMRPrimeBase) {N q a b i p u : ℕ}
    (hN : N.Perfect) (ho : Odd N) (hq : q.Prime) (ha : 0<a)
    (hform : N=q^a*b) (hqb : ¬q ∣ b) (hl : sigma 1 b=q^a*i)
    (hr : sigma 1 (q^a)*i=2*b) (hp : p.Prime) (hu : 0<u) (hi : i=p^(2*u)) : False := by
  obtain ⟨ha1,hσ⟩ := even_prime_power_index_eq_selected_sigma hN ho hq ha hform hqb hl hr hp hu hi
  have hbo := ho.of_dvd_nat (hform ▸ dvd_mul_left b _)
  have hp2 : p≠2 := by
    rintro rfl
    have h4 : 4 ∣ 2*b := hr ▸ hi ▸ (pow_dvd_pow 2 (by omega : 2≤2*u)).trans (dvd_mul_left _ _)
    have := hbo.not_two_dvd_nat
    omega
  have hpo := hp.odd_of_ne_two hp2
  obtain ⟨m,_,_,_,rfl⟩ := euler_form_of_odd_component_index hN ho hq ha hform hqb hl hr (hi ▸ hpo.pow)
  have hmo := ho.of_dvd_nat (hform ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _)
  rw [ha1,pow_one] at hform hl hr
  rw [hi] at hl hr
  obtain ⟨s,hso,_,_,_,hplus,hσs⟩ := even_prime_power_cofactor_split hq hp hmo hpo hu hl hr
  exact split_impossible bmr hp hpo hso hu hσ hplus hσs

#print axioms OddPerfect.EvenIndexWeb.no_even_prime_power_component

end OddPerfect.EvenIndexWeb
