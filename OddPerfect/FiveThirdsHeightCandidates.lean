module

public import OddPerfect.FiveThirdsResidualLengthCandidates
public import OddPerfect.FiveThirdsHighLengthFloors
public import OddPerfect.FiveThirdsNoSmallOutput
import Mathlib.Tactic.NormNum.Prime

/-!
# Candidate lengths after the supplier height and ten verified factor floors

BRANCH_MAP: A1. The ten prime lengths with verified billion-scale floors
all exceed 2819. The supplier-height theorem excludes each as a divisor
of the actual length at 61 in the eleven-prime two-residue family.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction

/-- Each of the ten high prime lengths is forbidden even as a divisor of
the actual exponent length. -/
theorem five_thirds_high_floor_length_excluded {d n : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) (row : n ∈ highFloorLengths) :
    ¬n ∣ d.factorization 61+1 := by
  have certified : 2819 < n ∧ n.Prime := by
    simp only [highFloorLengths, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨above,prime⟩ := certified
  intro len
  exact above.not_ge (five_thirds_prime_length_divisor_le_2819_of_no_small_output hd h hc small
    prime len (fun p pm => high_length_prime_floor row
      (Nat.prime_of_mem_primeFactors pm) (Nat.dvd_of_mem_primeFactors pm)))

/-- The prime lengths surviving the residual-factor and supplier-height exclusions. -/
@[expose] def heightLengthCandidates : List ℕ :=
  residualLengthCandidates.filter (fun n => !highFloorLengths.contains n)

theorem five_thirds_sixty_one_length_mem_height_candidates {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) :
    d.factorization 61+1 ∈ heightLengthCandidates := by
  refine List.mem_filter.mpr ⟨five_thirds_sixty_one_length_mem_residual_candidates hd h hc small, ?_⟩
  have none : d.factorization 61+1 ∉ highFloorLengths :=
    fun row => five_thirds_high_floor_length_excluded hd h hc small row dvd_rfl
  simp [none]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
theorem height_candidates_count :
    heightLengthCandidates.length = 347 ∧ heightLengthCandidates.min? = some 233 ∧
    heightLengthCandidates.max? = some 10733 := by decide +kernel

theorem height_candidates_distinct_prime :
    heightLengthCandidates.Nodup ∧ ∀ n ∈ heightLengthCandidates, Nat.Prime n :=
  ⟨residual_candidates_distinct_prime.1.filter _, fun n mem =>
    residual_candidates_distinct_prime.2 n (List.mem_filter.mp mem).1⟩

/-- Hence the exponent of 61 lies between 232 and 10732, inclusive. -/
theorem five_thirds_sixty_one_exponent_bounds_of_height_candidates {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) :
    232 ≤ d.factorization 61 ∧ d.factorization 61 ≤ 10732 := by
  have mem := five_thirds_sixty_one_length_mem_height_candidates hd h hc small
  have low := (List.min?_eq_some_iff.mp height_candidates_count.2.1).2 _ mem
  have high := (List.max?_eq_some_iff.mp height_candidates_count.2.2).2 _ mem
  omega

end OddPerfect.FiveThirds
