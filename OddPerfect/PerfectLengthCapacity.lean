module

public import OddPerfect.PerfectBrunComponents
public import OddPerfect.Valuations
import all OddPerfect.Primitive
import OddPerfect.SteuerwaldFree

/-!
# Output capacities for components of length divisible by three

BRANCH_MAP: ROOT. Closure argument: Eliminate an infinite bounded-exception
odd-perfect family whose exponents at each fixed split prime are individually
bounded, even when these bounds grow without limit as the prime varies.

Each selected component supplies at least one prime congruent to one modulo
three. If all such outputs lie in a fixed set, charge the input to one of
those primes and use the actual divisor-sum valuation at that prime.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- Split prime divisors of the quadratic component sum at x. -/
@[expose] def splitLengthOutputs (x : ℕ) : Finset ℕ :=
  (x^2+x+1).primeFactors.filter fun r => r%3=1

/-- Selected prime bases which themselves are one modulo three. -/
@[expose] def splitLengthBases (N : ℕ) : Finset ℕ :=
  (lengthThreeComponents N).filter fun r => r%3=1

theorem splitLengthOutputs_nonempty {x : ℕ} (hx : 1<x) : (splitLengthOutputs x).Nonempty := by
  obtain ⟨r,pr,ne,div⟩ := exists_other_prime_dvd_geom_sum hx Nat.prime_three (by decide)
  have fe : (∑ i ∈ range 3, x^i) = x^2+x+1 := by simp [sum_range_succ]; ring
  rw [fe] at div
  have mod := (prime_dvd_sq_add_self_add_one pr div).resolve_left ne
  exact ⟨r,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,div,by positivity⟩,mod⟩⟩

private theorem quadratic_dvd_true_sigma {N x : ℕ} (hx : x ∈ lengthThreeComponents N) :
    x^2+x+1 ∣ sigma 1 (x^N.factorization x) := by
  obtain ⟨base, len⟩ := mem_filter.mp hx
  have pr := Nat.prime_of_mem_primeFactors base
  have h := IndexComponent.sigma_dvd_of_length_dvd (e:=2) pr len
  have eval : sigma 1 (x^2) = x^2+x+1 := by
    rw [sigma_one_apply_prime_pow pr]
    simp [sum_range_succ]
    ring
  exact eval ▸ h

/-- Every split selected base supplies at least one copy of three. -/
theorem splitLengthBases_card_le_three {N : ℕ} (hN : N.Perfect) :
    (splitLengthBases N).card ≤ N.factorization 3 := by
  apply card_le_factorization_of_sigma_sources hN (by decide : Odd 3) Nat.prime_three
  · intro x hx
    exact (mem_filter.mp (mem_filter.mp hx).1).1
  · intro x hx
    obtain ⟨selected,one⟩ := mem_filter.mp hx
    have m : x ≡ 1 [MOD 3] := one
    have g := ((m.pow 2).add m).add (Nat.ModEq.refl 1)
    exact ((g.dvd_iff dvd_rfl).mpr (by decide)).trans (quadratic_dvd_true_sigma selected)

/-- Every split output occurs either outside the length-three set or as one
of the split bases inside that set. -/
theorem splitLengthOutputs_biUnion_card_le {N : ℕ} (hN : N.Perfect) :
    ((lengthThreeComponents N).biUnion splitLengthOutputs).card ≤
      (N.primeFactors \ lengthThreeComponents N).card + (splitLengthBases N).card := by
  apply (card_le_card (t:=(N.primeFactors \ lengthThreeComponents N) ∪ splitLengthBases N) ?_).trans
    (card_union_le _ _)
  intro r hr
  obtain ⟨x,hx,out⟩ := mem_biUnion.mp hr
  obtain ⟨member, mod⟩ := mem_filter.mp out
  have rm := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors member,
    (Nat.dvd_of_mem_primeFactors member).trans (lengthThreeComponents_quadratic_dvd hN hx),hN.2.ne'⟩
  by_cases sel : r ∈ lengthThreeComponents N
  · exact mem_union_right _ (mem_filter.mpr ⟨sel,mod⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨rm,sel⟩)

/-- A fixed output set can support at most the sum of its actual split-prime
valuations, regardless of how often those primes are outputs of other inputs. -/
theorem splitLengthOutputs_capacity {N : ℕ} (hN : N.Perfect) (U : Finset ℕ) :
    ((lengthThreeComponents N).filter (fun x => splitLengthOutputs x ⊆ U)).card ≤
      ∑ r ∈ U.filter (fun r => r.Prime ∧ r%3=1), N.factorization r := by
  classical
  let S := (lengthThreeComponents N).filter fun x => splitLengthOutputs x ⊆ U
  let V := U.filter fun r => r.Prime ∧ r%3=1
  have pick (x : ℕ) : ∃ r : ℕ, x ∈ S → r ∈ splitLengthOutputs x := by
    by_cases hx : x ∈ S
    · have xp := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hx).1).1
      obtain ⟨r,hr⟩ := splitLengthOutputs_nonempty xp.one_lt
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0,fun hs => False.elim (hx hs)⟩
  choose f hf using pick
  have visits : (S : Set ℕ).MapsTo f V := by
    intro x hx
    have out := hf x hx
    have info := mem_filter.mp out
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2 out, Nat.prime_of_mem_primeFactors info.1, info.2⟩
  change S.card ≤ ∑ r ∈ V,N.factorization r
  rw [card_eq_sum_card_fiberwise visits]
  apply sum_le_sum
  intro r hr
  obtain ⟨_,pr,mod⟩ := mem_filter.mp hr
  apply card_le_factorization_of_sigma_sources hN (pr.odd_of_ne_two (by omega)) pr
  · intro x hx
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  · intro x hx
    obtain ⟨xS,e⟩ := mem_filter.mp hx
    have hit : r ∈ splitLengthOutputs x := e ▸ hf x xS
    exact (Nat.dvd_of_mem_primeFactors (mem_filter.mp hit).1).trans
      (quadratic_dvd_true_sigma (mem_filter.mp xS).1)

end OddPerfect.FiveThirds
