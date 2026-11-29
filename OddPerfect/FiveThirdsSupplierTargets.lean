module

public import OddPerfect.FiveThirdsGeneralExponents
public import OddPerfect.Order
import Mathlib.FieldTheory.Finite.Basic
import OddPerfect.OddGeometricSquares
import Mathlib.Tactic.IntervalCases

/-!
# Odd-multiplicity targets in an order-five supplier block

BRANCH_MAP: A1.
Closure: Exclude suppliers whose fifth cyclotomic sum has at most one
two-modulo-three target of odd multiplicity when the 61-weight is even,
the base is three modulo four, or the base is one modulo five. A target may be the available prime five.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private abbrev block5 (x : ℕ) := 1 + x + x^2 + x^3 + x^4

private theorem block5_sigma {p : ℕ} (hp : p.Prime) : block5 p = sigma 1 (p^4) := by
  rw [sigma_one_apply_prime_pow hp]
  simp [block5, sum_range_succ]

/-- Every prime output other than five has exact order five at the source,
and its predecessor is a multiple of five. -/
theorem fifth_sigma_target_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq5 : q ≠ 5) (hd : q ∣ sigma 1 (p^4)) :
    orderOf (p : ZMod q) = 5 ∧ 5 ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff hp hq] at hd
  have hn : (p : ZMod q) ≠ 1 := by
    intro h1
    rw [ite_eq_left h1] at hd
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp hd)
  rw [ite_eq_right hn] at hd
  have ho := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left
    (fun he => hn (orderOf_eq_one_iff.mp he))
  have hz : (p : ZMod q) ≠ 0 := by
    intro h0
    rw [h0,orderOf_zero] at ho
    contradiction
  exact ⟨ho,ho ▸ ZMod.orderOf_dvd_card_sub_one hz⟩

private theorem block5_mod (x m : ℕ) : block5 x % m = block5 (x%m) % m := by
  have h := (Nat.mod_modEq x m).symm
  exact ((((Nat.ModEq.refl 1).add h).add (h.pow 2)).add (h.pow 3)).add (h.pow 4)

private theorem no_thirteen (p : ℕ) : ¬13 ∣ block5 p := by
  intro hd
  have h0 := Nat.mod_eq_zero_of_dvd hd
  rw [block5_mod] at h0
  have check : ∀ i : Fin 13, block5 i % 13 ≠ 0 := by decide
  exact check ⟨p%13, Nat.mod_lt _ (by decide)⟩ h0

/-- For a nonsquare that is one modulo three and has only prime divisors
two modulo three, at least two different prime valuations are odd. -/
private theorem two_odd_factors {n : ℕ} (hm : n%3 = 1) (hn : ¬IsSquare n)
    (hres : ∀ q : ℕ, q.Prime → q ∣ n → q%3 = 2) :
    ∃ q r : ℕ, q ≠ r ∧ q.Prime ∧ Odd (n.factorization q) ∧ r.Prime ∧ Odd (n.factorization r) := by
  obtain ⟨q,hq,ho⟩ : ∃ q, q.Prime ∧ Odd (n.factorization q) := by
    by_contra! h
    exact hn (Nat.isSquare_iff_even_factorization.mpr h)
  have hd : q ∣ n := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at ho
    exact (by decide : ¬Odd 0) ho
  have hq3 := hres q hq hd
  by_contra! h
  have hs : IsSquare (ordCompl[q] n) := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro r hr
    rw [Nat.factorization_ordCompl]
    by_cases he : r = q
    · subst r; simp
    · rw [Finsupp.erase_ne he]
      exact h q r (Ne.symm he) hq ho hr
  obtain ⟨s,hs⟩ := hs
  obtain ⟨k,hk⟩ := ho
  have he : n = q * ((q^k*s)^2) := by
    calc
      n = q^(n.factorization q) * ordCompl[q] n := (Nat.ordProj_mul_ordCompl_eq_self ..).symm
      _ = _ := by rw [hs,hk,show 2*k+1=k+k+1 by omega,pow_succ,pow_add]; ring
  have hmod : (q * (q^k*s)^2)%3 = (2*((q^k*s)%3)^2)%3 :=
    (show q ≡ 2 [MOD 3] from hq3).mul ((Nat.mod_modEq (q^k*s) 3).symm.pow 2)
  have chk : ∀ j : Fin 3, (2*(j:ℕ)^2)%3 ≠ 1 := by decide
  exact chk ⟨(q^k*s)%3,Nat.mod_lt _ (by decide)⟩ (hmod.symm.trans (he ▸ hm))

private theorem complement_not_square {p : ℕ} (hp : p.Prime) (hp3 : p%3 = 2)
    (hp4 : Even ((block5 p).factorization 61) ∨ p%4 = 3 ∨ p%5 = 1) :
    ¬IsSquare (ordCompl[61] (block5 p)) := by
  rintro ⟨s,hs⟩
  have he := (Nat.ordProj_mul_ordCompl_eq_self (block5 p) 61).symm
  rw [hs] at he
  rcases Nat.even_or_odd ((block5 p).factorization 61) with ⟨k,hk⟩ | ⟨k,hk⟩
  · have sq : IsSquare (sigma 1 (p^4)) := by
      rw [← block5_sigma hp]
      exact ⟨61^k*s,by rw [he,hk,pow_add]; ring⟩
    have := ((sigma_prime_pow_isSquare_iff_of_even hp (by decide) (by decide)).mp sq).1
    omega
  · have he' : block5 p = 61*(61^k*s)^2 := by
      calc
        _ = 61^((block5 p).factorization 61)*(s*s) := he
        _ = _ := by rw [hk,show 2*k+1=k+k+1 by omega,pow_succ,pow_add]; ring
    have forbid (m t : ℕ) (hm : 0 < m) (hres : block5 p % m = t)
        (chk : ∀ j : Fin m, (61*(j:ℕ)^2)%m ≠ t) : False := by
      have modEq : (61*(61^k*s)^2)%m = (61*((61^k*s)%m)^2)%m :=
        (Nat.ModEq.refl 61).mul ((Nat.mod_modEq (61^k*s) m).symm.pow 2)
      exact chk ⟨(61^k*s)%m,Nat.mod_lt _ hm⟩ (modEq.symm.trans (he' ▸ hres))
    rcases hp4.resolve_left (by rintro ⟨j,hj⟩; omega) with hm4|hm5
    · apply forbid 8 1 (by decide) _ (by decide)
      rw [block5_mod]
      have hh : p%8 = 3 ∨ p%8 = 7 := by omega
      rcases hh with h|h <;> rw [h] <;> decide
    · apply forbid 25 5 (by decide) _ (by decide)
      rw [block5_mod]
      have hh : p%25=1 ∨ p%25=6 ∨ p%25=11 ∨ p%25=16 ∨ p%25=21 := by omega
      rcases hh with h|h|h|h|h <;> rw [h] <;> decide

/-- At a genuine cofactor length divisible by five, the stated parity
condition forces two different two-modulo-three prime outputs of odd
multiplicity in the fourth-power divisor sum. Each belongs to the
cofactor or is its single possible output at five. -/
theorem cofactor_two_odd_fifth_targets {v p : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3 = 1 → q = 61)
    (hp : p ∈ v.primeFactors) (hp3 : p%3 = 2) (hlen : 5 ∣ v.factorization p+1)
    (hpar : Even ((sigma 1 (p^4)).factorization 61) ∨ p%4 = 3 ∨ p%5 = 1) :
    ∃ q r : ℕ, q ≠ r ∧
      (q.Prime ∧ q%3 = 2 ∧ Odd ((sigma 1 (p^4)).factorization q) ∧ (q=5 ∨ q ∈ v.primeFactors.erase p)) ∧
      (r.Prime ∧ r%3 = 2 ∧ Odd ((sigma 1 (p^4)).factorization r) ∧ (r=5 ∨ r ∈ v.primeFactors.erase p)) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [← block5_sigma hprime] at hpar ⊢
  let G := block5 p
  let C := ordCompl[61] G
  have hG : G ≠ 0 := by dsimp [G,block5]; omega
  have h3 : G%3 = 1 := by rw [show G=block5 p by rfl,block5_mod,hp3]; decide
  have decomp : 61^(G.factorization 61) * C = G := Nat.ordProj_mul_ordCompl_eq_self ..
  have hc3 : C%3 = 1 := by
    have ha : 61^(G.factorization 61) ≡ 1 [MOD 3] := by
      simpa only [one_pow] using (show 61 ≡ 1 [MOD 3] by decide).pow (G.factorization 61)
    have hm := ha.mul (Nat.ModEq.refl C)
    simpa only [decomp,one_mul,Nat.ModEq,h3,eq_comm] using hm
  have hco : sigma 1 (p^v.factorization p) ∣ sigma 1 v := by
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hv.ne']
    exact dvd_prod_of_mem _ hp
  have hd : G ∣ 65*v := by
    rw [← h,show G = sigma 1 (p^4) from block5_sigma hprime]
    exact dvd_mul_of_dvd_right ((IndexComponent.sigma_dvd_of_length_dvd hprime hlen).trans hco) _
  have away : ¬61 ∣ C := Nat.not_dvd_ordCompl (by decide) hG
  have loc {q : ℕ} (hq : q.Prime) (hqC : q ∣ C) : q=5 ∨ q ∈ v.primeFactors.erase p := by
    have hqG := hqC.trans (Nat.ordCompl_dvd G 61)
    rcases hq.dvd_mul.mp (hqG.trans hd) with h65|hvq
    · have hf : q ∣ 5*13 := h65
      rcases hq.dvd_mul.mp hf with h5|h13
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5)
      · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h13
        exact (no_thirteen p (he ▸ hqG)).elim
    · have hne : q ≠ p := by
        intro heq
        have hm : block5 p % p = 0 := Nat.mod_eq_zero_of_dvd (heq ▸ hqG : p ∣ G)
        rw [block5_mod,Nat.mod_self,show block5 0=1 by decide,Nat.mod_eq_of_lt hprime.one_lt] at hm
        contradiction
      exact .inr (mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hq,hvq,hv.ne'⟩⟩)
  have res {q : ℕ} (hq : q.Prime) (hqC : q ∣ C) : q%3 = 2 := by
    obtain rfl|hc := loc hq hqC
    · decide
    have hm : q%3 ≠ 1 := fun hq1 => away ((hs q (mem_of_mem_erase hc) hq1) ▸ hqC)
    have hzero : ¬3 ∣ q := by
      intro hq3; have := hq3.trans hqC; omega
    omega
  obtain ⟨q,r,ne,hq,oq,hr,orr⟩ := two_odd_factors hc3 (complement_not_square hprime hp3 hpar)
    (fun _ hp hd => res hp hd)
  have lift {q : ℕ} (hq : q.Prime) (hodd : Odd (C.factorization q)) :
      q.Prime ∧ q%3 = 2 ∧ Odd (G.factorization q) ∧ (q=5 ∨ q∈v.primeFactors.erase p) := by
    have hdq : q ∣ C := by
      by_contra hnd
      rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hodd
      exact (by decide : ¬Odd 0) hodd
    have neq : q ≠ 61 := by rintro rfl; exact away hdq
    have hf : C.factorization q = G.factorization q := by
      rw [show C = ordCompl[61] G by rfl, Nat.factorization_ordCompl,Finsupp.erase_ne neq]
    exact ⟨hq,res hq hdq,hf ▸ hodd,loc hq hdq⟩
  exact ⟨q,r,ne,lift hq oq,lift hr orr⟩

end OddPerfect.FiveThirds
