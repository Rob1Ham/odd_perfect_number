module

public import OddPerfect.FiveThirdsLargeReturn
public import OddPerfect.FiveThirdsSmallSupport
public import OddPerfect.FiveThirdsIntervalInput
import Mathlib.Tactic.NormNum.Prime

/-!
# Ordering the eight remaining primes

BRANCH_MAP: A1.
Closure: under the eight-prime hypothesis, expose the five free bases in
strict order below an actual largest prime so that prefix and terminal
interval certificates apply to the same components.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem list_of_length_five {l : List ℕ} (h : l.length=5) :
    ∃ a b c d x, l = [a,b,c,d,x] := by
  rcases l with _|⟨a,l⟩ <;> simp_all
  rcases l with _|⟨b,l⟩ <;> simp_all
  rcases l with _|⟨c,l⟩ <;> simp_all
  rcases l with _|⟨d,l⟩ <;> simp_all
  rcases l with _|⟨x,l⟩ <;> simp_all

/-- Expose all free bases in increasing order and reserve the actual largest. -/
theorem eight_ordered_bases {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h : ResidualBalance u)
    (hs : ∀ q ∈ u.primeFactors, q%3=2) (hk : u.primeFactors.card = 8) :
    ∃ a b c d x P : ℕ, P ∈ u.primeFactors ∧ 7000000000000 < P ∧
      freeBases u P = [a,b,c,d,x] ∧ a<b ∧ b<c ∧ c<d ∧ d<x ∧ x<P ∧
      u.primeFactors = {131,21491,a,b,c,d,x,P} := by
  obtain ⟨Q,hQ,hQbig⟩ := residual_large_prime_of_card_le_nine hu hsq h hs (by omega)
  let P := u.primeFactors.max' ⟨Q,hQ⟩
  have hP : P ∈ u.primeFactors := u.primeFactors.max'_mem ⟨Q,hQ⟩
  have htop {p : ℕ} (hp : p ∈ u.primeFactors) : p ≤ P := le_max' _ p hp
  have hbig : 7000000000000 < P := hQbig.trans_le (htop hQ)
  have hlen := freeBases_length hu h hP (show 21491<P by omega)
  have hfive : (freeBases u P).length = 5 := by omega
  obtain ⟨a,b,c,d,x,hl⟩ := list_of_length_five hfive
  have pair := freeBases_sorted u P
  rw [hl] at pair
  have ab := (List.pairwise_cons.mp pair).1 b (by simp)
  have bc := (List.pairwise_cons.mp pair.tail).1 c (by simp)
  have cd := (List.pairwise_cons.mp pair.tail.tail).1 d (by simp)
  have dx := (List.pairwise_cons.mp pair.tail.tail.tail).1 x (by simp)
  have hxf : x ∈ freeBases u P := by simp [hl]
  obtain ⟨hxu,_,_,hne⟩ := mem_freeBases.mp hxf
  refine ⟨a,b,c,d,x,P,hP,hbig,hl,ab,bc,cd,dx,(htop hxu).lt_of_ne hne,?_⟩
  obtain ⟨hd1,hd2⟩ := FiveThirdsCofactor.residual_forced_primes h
  have hm1 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 131),hd1,hu⟩
  have hm2 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 21491),hd2,hu⟩
  ext p
  have hm : p∈[a,b,c,d,x] ↔ p ∈ u.primeFactors ∧ p≠131 ∧ p≠21491 ∧ p≠P :=
    hl ▸ (mem_freeBases (u := u) (P := P) (p := p))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  simp only [mem_insert, mem_singleton]
  by_cases h1 : p=131
  · subst p; simp [hm1]
  by_cases h2 : p=21491
  · subst p; simp [hm2]
  by_cases h3 : p=P
  · subst p; simp [hP]
  simp only [h1,h2,h3,false_or,or_false]
  exact ⟨fun hp => hm.mpr ⟨hp,h1,h2,h3⟩, fun hp => (hm.mp hp).1⟩

end OddPerfect.FiveThirds
