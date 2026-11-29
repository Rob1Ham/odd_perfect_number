module

public import OddPerfect.PerfectSquareCanonical
public import OddPerfect.Valuations

/-!
# The square tail after relocating the 13² component

BRANCH_MAP: ROOT, five-thirds with 3² and 13². In any perfect number with
the stated valuations at 5, 3, and 13, the components at 5 and 13 exhaust
the three-adic divisor-sum budget. Moving 13² into the specified part
therefore leaves only square bases that are three or two modulo three.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset SquareTail

/-- The components at 5 and 13 are the only ones whose divisor sums contain
3. This conclusion uses perfectness and the three specified exact valuations. -/
theorem thirteen_only_three_sources {N p : ℕ} (hN : N.Perfect) (h5 : N.factorization 5=1)
    (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) (hm : p∈N.primeFactors)
    (hd : 3 ∣ sigma 1 (p^N.factorization p)) : p=5 ∨ p=13 := by
  by_contra! hn
  have h5m : 5∈N.primeFactors := Finsupp.mem_support_iff.mpr (by
    change N.factorization 5≠0
    omega)
  have h13m : 13∈N.primeFactors := Finsupp.mem_support_iff.mpr (by
    change N.factorization 13≠0
    omega)
  have hsub : ({5,13,p} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> assumption
  have count := card_le_factorization_of_sigma_sources hN (by decide : Odd 3) Nat.prime_three
    {5,13,p} hsub (by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl
      · rw [h5,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
        decide
      · rw [h13,sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
        decide
      · exact hd)
  have hc : ({5,13,p} : Finset ℕ).card=3 := by simp [hn.1.symm,hn.2.symm]
  omega

/-- The sole square base congruent to one modulo three is 13. -/
theorem thirteen_unique_one_mod_three_square {N p : ℕ} (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    p∈N.primeFactors ∧ N.factorization p=2 ∧ p%3=1 ↔ p=13 := by
  constructor
  · rintro ⟨hm,he,hmod⟩
    have hd : 3 ∣ sigma 1 (p^N.factorization p) := by
      rw [he,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hm)]
      simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one]
      have hc : p ≡ 1 [MOD 3] := hmod
      exact Nat.dvd_of_mod_eq_zero (((Nat.ModEq.refl 1).add hc).add (hc.pow 2))
    exact (thirteen_only_three_sources hN h5 h3 h13 hm hd).resolve_left (by omega)
  · rintro rfl
    refine ⟨?_,h13,by decide⟩
    change 13∈N.factorization.support
    rw [Finsupp.mem_support_iff]
    change N.factorization 13≠0
    omega

/-- Relocating 13² from the canonical square part gives a coprime split
of N. The remaining square part retains its 3² and has no base one modulo three. -/
theorem thirteen_square_tail_split {N : ℕ} (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    let T := 169*fixedPart N
    let U := squarePart N/169
    0<T ∧ 0<U ∧ T.Coprime U ∧ T*U=N ∧ U.factorization 3=2 ∧
      ∀ p∈U.primeFactors, U.factorization p=2 ∧ p%3≠1 := by
  let U := squarePart N/169
  have hsp := squarePart_pos N
  have hfp := fixedPart_pos N
  have hp13 : Nat.Prime 13 := by decide
  have hv13 : (squarePart N).factorization 13=2 := by simp [squarePart_valuation,h13]
  have hord : U=ordCompl[13] (squarePart N) := by
    change squarePart N/169=squarePart N/13^(squarePart N).factorization 13
    rw [hv13]
    rfl
  have hU : 0<U := hord ▸ Nat.ordCompl_pos 13 hsp.ne'
  have hUn : ¬13∣U := hord ▸ Nat.not_dvd_ordCompl hp13 hsp.ne'
  have hUd : U∣squarePart N := hord ▸ Nat.ordCompl_dvd _ _
  have hprod : 169*U=squarePart N := by
    have he := Nat.ordProj_mul_ordCompl_eq_self (squarePart N) 13
    change 13^(squarePart N).factorization 13 * ordCompl[13] (squarePart N)=squarePart N at he
    simpa only [hv13,U,show (13:ℕ)^2=169 by decide] using he
  have hc13 : Nat.Coprime 169 U := (hp13.coprime_iff_not_dvd.mpr hUn).pow_left 2
  have hc := hc13.mul_left ((fixedPart_coprime_squarePart N).coprime_dvd_right hUd)
  have hval (p : ℕ) (hne : p≠13) : U.factorization p=(squarePart N).factorization p := by
    have he := congrArg (fun x : ℕ => x.factorization p) hprod
    rw [Nat.factorization_mul (by decide : 169≠0) hU.ne', Finsupp.add_apply,
      show (169:ℕ)=13^2 from rfl, hp13.factorization_pow,Finsupp.single_eq_of_ne hne,zero_add] at he
    exact he
  refine ⟨Nat.mul_pos (by decide) hfp,hU,hc,?_,?_,?_⟩
  · change 169*fixedPart N*U=N
    calc
      169*fixedPart N*U = fixedPart N*(169*U) := by ac_rfl
      _ = N := by rw [hprod,fixedPart_mul_squarePart hN.2.ne']
  · change U.factorization 3=2
    simp [hval 3 (by decide),squarePart_valuation,h3]
  · intro p hm
    change p∈U.primeFactors at hm
    have hne : p≠13 := fun e => hUn (e ▸ Nat.dvd_of_mem_primeFactors hm)
    have hspm := Nat.primeFactors_mono hUd hsp.ne' hm
    have he := squarePart_all_two hspm
    have heN : N.factorization p=2 := by
      rw [squarePart_valuation] at he
      split at he <;> omega
    have hpm : p∈N.primeFactors := Finsupp.mem_support_iff.mpr (by
      change N.factorization p≠0
      omega)
    exact ⟨(hval p hne).trans he, fun hmod => hne
      ((thirteen_unique_one_mod_three_square hN h5 h3 h13).mp ⟨hpm,heN,hmod⟩)⟩

end OddPerfect.FiveThirds
