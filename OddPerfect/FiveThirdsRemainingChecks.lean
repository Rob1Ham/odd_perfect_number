module

public import OddPerfect.FiveThirdsFortyChecks
public import OddPerfect.FiveThirdsCertifiedPairs

/-!
# The remaining numerical premise for thirteen distinct prime divisors

BRANCH_MAP: A1.
Closure: remove every kernel-certified pair from the thirteen-prime implication.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction EightTerminal

/-- The exact ordered pairs whose truth values are still needed. -/
@[expose] def pendingPrimePairs : List (ℕ × ℕ) :=
  remainingPrimePairs.filter fun z => !(z.1 == 29 && certified29.contains z.2)

/-- The unproved arithmetic premises, in the order used by the replay. -/
theorem pendingPrimePairs_eq : pendingPrimePairs =
    [(41,71), (47,59), (47,83), (29,647), (29,641), (29,617),
      (29,599), (29,593), (29,587), (29,569), (29,563), (29,557),
      (29,521), (29,509), (29,503), (29,491), (29,479), (29,467),
      (29,461), (29,449), (29,443), (29,431), (29,419), (29,401),
      (29,389), (29,383), (29,359), (29,353), (29,347), (29,317),
      (29,311), (29,293), (29,281), (29,269), (29,263), (29,251)] := by
  have swap : secondPrimes29 =
      (List.range' 251 450).filter (fun p => p%6==5 && decide p.Prime) := by
    unfold secondPrimes29
    congr 1
    funext p
    exact Bool.and_comm ..
  rw [pendingPrimePairs,remainingPrimePairs,swap]
  decide +kernel

@[expose] def pendingPrimeChecks : Bool := pendingPrimePairs.all remainingPairCheck

theorem five_thirds_fourth_card_ge_thirteen_of_remaining_checks {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (he : d.factorization 61 = 4) (checks : pendingPrimeChecks = true) :
    13 ≤ (5*d).primeFactors.card := by
  apply five_thirds_fourth_card_ge_thirteen_of_forty_checks hd h hc he
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ hab
  by_cases done : a=29 ∧ b ∈ certified29
  · rcases done with ⟨rfl, hb⟩
    exact List.all_eq_true.mp certified29_all b hb
  · apply List.all_eq_true.mp (show pendingPrimePairs.all remainingPairCheck = true from checks)
    apply List.mem_filter.mpr
    refine ⟨hab, ?_⟩
    by_cases ha : a = 29
    · have hb : b ∉ certified29 := fun hb => done ⟨ha,hb⟩
      simp [ha,hb]
    · simp [ha]

end OddPerfect.FiveThirds
