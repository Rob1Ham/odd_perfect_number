module

public import OddPerfect.FiveThirdsWitnessStep
import Mathlib.Data.Nat.Log

/-!
# An executable bounded search for five-thirds witnesses

BRANCH_MAP: ROOT (five-thirds).
Closure: For any supplied finite D, a passing branch constructs a true
five-thirds witness and every true d ≤ D follows a checked path.

Every true step consumes at least half the remaining cofactor, so the recursion
uses only one more than the binary logarithm of the bound. A node stores its
selected prime powers and their divisor sum. The next prime
comes from the reduced denominator. Each child adds a fresh prime power that
fits the remaining budget and updates the divisor sum by a geometric series.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction

namespace BoundedWitness

@[expose] def storedDenominator (s z : ℕ) : ℕ :=
  (((5*s : ℕ) : ℚ)/((3*z : ℕ) : ℚ)).den

@[expose] def extendWitness (s z p e : ℕ) : ℕ × ℕ :=
  let m := p^e
  (s*m, z*((m*p-1)/(p-1)))

private theorem extended_sum {s p e : ℕ} (hp : p.Prime) (hfresh : ¬p ∣ s) :
    (extendWitness s (sigma 1 s) p e).2 = sigma 1 (s*p^e) := by
  have hgeom : sigma 1 (p^e)*(p-1) = p^e*p-1 := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_lt.le, pow_succ]
  have hcop := (hp.coprime_iff_not_dvd.mpr hfresh).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  unfold extendWitness
  dsimp only
  rw [←hgeom, Nat.mul_div_cancel _ (by have := hp.one_lt; omega)]

@[expose] def witnessChildren (D s z : ℕ) : List (ℕ × ℕ) :=
  let b := storedDenominator s z
  if 1 < b ∧ b ≤ D/s then
    let p := b.minFac
    if p ∣ s then [] else
      ((List.range ((D/s).log2+1)).filter fun e =>
        decide (0<e ∧ e%2=0 ∧ s*p^e≤D)).map (extendWitness s z p)
  else []

@[expose] def witnessNode (D fuel s z : ℕ) : List ℕ :=
  if 0<s ∧ s≤D then
    if 3*z=5*s then [s] else
      match fuel with
      | 0 => []
      | f+1 => (witnessChildren D s z).flatMap fun v => witnessNode D f v.1 v.2
  else []
termination_by structural fuel

private theorem child_sum {D s : ℕ} {v : ℕ × ℕ}
    (hv : v ∈ witnessChildren D s (sigma 1 s)) : v.2 = sigma 1 v.1 := by
  unfold witnessChildren at hv
  dsimp only at hv
  split at hv
  next hb =>
    split at hv
    next => simp at hv
    next hfresh =>
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
      exact extended_sum (Nat.minFac_prime (by have := hb.1; omega)) hfresh
  next => simp at hv

private theorem node_sound {D fuel s z d : ℕ} (hz : z=sigma 1 s)
    (hw : d ∈ witnessNode D fuel s z) : 0<d ∧ d≤D ∧ 3*sigma 1 d=5*d := by
  induction fuel generalizing s z with
  | zero =>
    rw [witnessNode] at hw
    split at hw
    next valid =>
      split at hw
      next terminal =>
        obtain rfl := List.mem_singleton.mp hw
        exact ⟨valid.1,valid.2,hz ▸ terminal⟩
      next => simp at hw
    next => simp at hw
  | succ f ih =>
    rw [witnessNode] at hw
    split at hw
    next valid =>
      split at hw
      next terminal =>
        obtain rfl := List.mem_singleton.mp hw
        exact ⟨valid.1,valid.2,hz ▸ terminal⟩
      next =>
        obtain ⟨v, hv, hd⟩ := List.mem_flatMap.mp hw
        exact ih (child_sum (hz ▸ hv)) hd
    next => simp at hw

private theorem node_complete {D fuel s t : ℕ} (hs : 0<s) (ht : 0<t) (hc : s.Coprime t)
    (h : 3*sigma 1 (s*t)=5*(s*t)) (hbound : s*t≤D) (hfuel : t<2^fuel) :
    s*t ∈ witnessNode D fuel s (sigma 1 s) := by
  induction fuel generalizing s t with
  | zero => simp at hfuel; omega
  | succ f ih =>
    have hsD : s≤D := (Nat.le_mul_of_pos_right s ht).trans hbound
    rw [witnessNode, ite_eq_left ⟨hs,hsD⟩]
    by_cases ht1 : t=1
    · subst t
      have hterminal : 3*sigma 1 s=5*s := by simpa using h
      simp [hterminal]
    have ht' : 1<t := by omega
    have hn : 3*sigma 1 s≠5*s := by
      intro heq
      exact ht1 ((witness_residual_one_iff hs ht hc h).mp
        ((witness_terminal_iff hs).mpr ((FiveThirdsCofactor.weiner_iff hs).mp heq)))
    rw [ite_eq_right hn]
    let q := witnessResidualIndex s
    let p := q.den.minFac
    let e := t.factorization p
    let r := ordCompl[p] t
    obtain ⟨hp,hpt,hfresh,he,hev,hr,hrlt,_,hsplit,hcop,hbal⟩ :=
      witness_forced_prime_step hs ht' hc h q.reduced (Nat.pos_of_ne_zero q.den_nz)
        (witness_residual_fraction hs)
    change p.Prime at hp
    change t=p^e*r at hsplit
    have hnext : (s*p^e)*r=s*t := by rw [Nat.mul_assoc,←hsplit]
    have hfit : s*p^e≤D := (Nat.le_mul_of_pos_right _ hr).trans (hnext.le.trans hbound)
    have hpow : 2^e ≤ D/s := (Nat.le_div_iff_mul_le hs).mpr (by
      simpa [Nat.mul_comm] using (Nat.mul_le_mul_left s (Nat.pow_le_pow_left hp.two_le e)).trans hfit)
    have hel : e ≤ (D/s).log2 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by decide) hpow
    obtain ⟨hb, hbt, _⟩ := witness_canonical_denominator hs ht' hc h
    have hbcap : q.den≤D/s :=
      (Nat.le_of_dvd ht hbt).trans ((Nat.le_div_iff_mul_le hs).mpr (by simpa only [Nat.mul_comm t s] using hbound))
    have hv : extendWitness s (sigma 1 s) p e ∈ witnessChildren D s (sigma 1 s) := by
      change _ ∈ (if 1<q.den ∧ q.den≤D/s then
        if p ∣ s then [] else
          ((List.range ((D/s).log2+1)).filter fun i =>
            decide (0<i ∧ i%2=0 ∧ s*p^i≤D)).map (extendWitness s (sigma 1 s) p)
        else [])
      rw [ite_eq_left ⟨hb,hbcap⟩,ite_eq_right hfresh]
      exact List.mem_map.mpr ⟨e,List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨he,Nat.even_iff.mp hev,hfit⟩⟩,rfl⟩
    refine List.mem_flatMap.mpr ⟨_,hv,?_⟩
    change s*t ∈ witnessNode D f (s*p^e) (extendWitness s (sigma 1 s) p e).2
    rw [extended_sum hp hfresh,←hnext]
    have hhalf : 2*r≤t := by
      rw [hsplit]
      exact Nat.mul_le_mul_right _ (one_lt_pow₀ hp.one_lt he.ne')
    rw [pow_succ] at hfuel
    exact ih (Nat.mul_pos hs (pow_pos hp.pos e)) hr hcop hbal (hnext.le.trans hbound)
      (by omega)

end BoundedWitness

open BoundedWitness

/-- Enumerate the positive five-thirds witnesses up to the inclusive bound D. -/
@[expose] def boundedWitnesses (D : ℕ) : List ℕ := witnessNode D (D.log2+1) 1 1

/-- The enumeration returns exactly the individual positive witnesses in its interval. -/
theorem mem_boundedWitnesses_iff {D d : ℕ} :
    d ∈ boundedWitnesses D ↔ 0<d ∧ d≤D ∧ 3*sigma 1 d=5*d := by
  constructor
  · exact BoundedWitness.node_sound (s:=1) (z:=1) (by simp)
  · rintro ⟨hd, hD, heq⟩
    have hfuel : d < 2^(D.log2+1) := by
      rw [Nat.log2_eq_log_two]
      exact hD.trans_lt (Nat.lt_pow_succ_log_self (by decide) D)
    simpa [boundedWitnesses] using (BoundedWitness.node_complete (D:=D) (s:=1) (t:=d)
      (by decide) hd (by simp) (by simpa using heq) (by simpa using hD) hfuel)

/-- Decide whether the specified finite interval contains a witness. -/
@[expose] def boundedWitnessCheck (D : ℕ) : Bool := !(boundedWitnesses D).isEmpty

theorem boundedWitnessCheck_iff (D : ℕ) :
    boundedWitnessCheck D=true ↔ ∃ d, 0<d ∧ d≤D ∧ 3*sigma 1 d=5*d := by
  simp only [boundedWitnessCheck, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
    mem_boundedWitnesses_iff]

/-- A successful bounded search is equivalent to a genuine odd perfect number
of the five-thirds form with its cofactor in the supplied interval. -/
theorem boundedWitnessCheck_iff_odd_perfect (D : ℕ) :
    boundedWitnessCheck D=true ↔ ∃ d, 0<d ∧ d≤D ∧ Odd (5*d) ∧ (5*d).Perfect ∧ ¬5∣d := by
  rw [boundedWitnessCheck_iff]
  exact exists_congr fun d => and_congr_right fun hd => and_congr_right fun _ =>
    FiveThirdsCofactor.weiner_iff hd

end OddPerfect.FiveThirds
