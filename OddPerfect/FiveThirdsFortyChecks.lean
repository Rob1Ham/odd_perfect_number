module

public import OddPerfect.FiveThirds257
public import OddPerfect.FiveThirdsEightMinima
public import OddPerfect.FiveThirdsEightFiniteChecks
public import OddPerfect.FiveThirdsResidualCard
import all OddPerfect.FiveThirdsEightFiniteChecks

/-!
# Forty sufficient checks for thirteen distinct primes

BRANCH_MAP: A1.
Closure: reduce the whole exact-four thirteen-prime bound to thirty-seven
pairs starting with 29 and three other pairs.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction EightTerminal

/-- Each pair specifies the first two free primes after the fixed and largest bases are reserved. -/
@[expose] def remainingPrimePairs : List (ℕ × ℕ) :=
  [(41,71),(47,59),(47,83)] ++
    ((secondPrimes29.filter (· != 257)).reverse.map (fun b => (29,b)))

@[expose] def remainingPairCheck : ℕ × ℕ → Bool
  | (29,b) => pairCheck29 b
  | (41,b) => check41 b
  | (47,b) => check47 b
  | _ => false

@[expose] def fortyPrimeChecks : Bool := remainingPrimePairs.all remainingPairCheck

/-- The manifest has forty distinct entries. Checking its size never evaluates a pair check. -/
theorem remainingPrimePairs_size : remainingPrimePairs.length = 40 ∧ remainingPrimePairs.Nodup := by
  have swap : secondPrimes29 =
      (List.range' 251 450).filter (fun p => p%6==5 && decide p.Prime) := by
    unfold secondPrimes29
    congr 1
    funext p
    exact Bool.and_comm ..
  constructor
  · rw [remainingPrimePairs,swap]
    decide +kernel
  · unfold remainingPrimePairs
    apply List.Nodup.append (by decide)
    · apply List.Nodup.map (fun _ _ equal => congrArg Prod.snd equal)
      exact List.nodup_reverse.mpr (List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range'))
    · intro pair inside mapped
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp mapped
      simp at inside

private theorem mem_remaining29 {b : ℕ} (hb : b ∈ secondPrimes29) (hne : b ≠ 257) :
    (29,b) ∈ remainingPrimePairs :=
  List.mem_append_right _ (List.mem_map.mpr
    ⟨b, List.mem_reverse.mpr (List.mem_filter.mpr ⟨hb,bne_iff_ne.mpr hne⟩),rfl⟩)

private theorem mem_remaining_small {a b : ℕ} (h : (a,b) ∈ [(41,71),(47,59),(47,83)]) :
    (a,b) ∈ remainingPrimePairs := List.mem_append_left _ h

/-- Only the forty manifest entries remain as numerical premises. -/
theorem five_thirds_fourth_card_ge_thirteen_of_forty_checks {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (he : d.factorization 61 = 4) (checks : fortyPrimeChecks = true) :
    13 ≤ (5*d).primeFactors.card := by
  by_contra! low
  have absent : ¬257 ∣ d := by
    intro h257
    have := five_thirds_fourth_card_ge_fifteen_of_257 hd h hc he h257
    omega
  obtain ⟨u,hu,square,balance,support,decomp,total⟩ := five_thirds_fourth_support_card hd h hc he
  have lower := residual_card_ge_eight hu.ne' square balance support
  obtain ⟨a,b,c,t,x,P,hP,big,hf,_,_,_,_,_,_,_,cases⟩ :=
    eight_remaining_prefixes hu.ne' square balance support (by omega)
  have run := List.all_eq_true.mp (show remainingPrimePairs.all remainingPairCheck = true from checks)
  rcases cases with ⟨rfl,lo,hi⟩ | ⟨rfl,rfl⟩ | ⟨rfl,bs⟩
  · have bmem : b ∈ freeBases u P := by simp [hf]
    have ne : b ≠ 257 := by
      rintro rfl
      apply absent
      rw [decomp]
      exact (Nat.dvd_of_mem_primeFactors (mem_freeBases.mp bmem).1).trans (dvd_mul_left _ _)
    have adm := freeBases_admissible (P:=P) hu.ne' square balance support b bmem
    have allowed : b ∈ secondPrimes29 := by
      simp only [secondPrimes29,List.mem_filter,List.mem_range'_1,Bool.and_eq_true,
        decide_eq_true_eq,beq_iff_eq]
      exact ⟨⟨lo,by omega⟩,adm.2.1,adm.2.2.1⟩
    exact twenty_nine_no_pair_of_check (xs:=[c,t,x]) hu.ne' square balance support hP big rfl
      (run (29,b) (mem_remaining29 allowed ne)) hf
  · exact no_pair_41 (xs:=[c,t,x]) hu.ne' square balance support hP big rfl
      (run (41,71) (mem_remaining_small (by decide))) hf
  · have bmem : b ∈ [59,83] := by
      rcases bs with ⟨rfl,_,_⟩ | rfl <;> decide
    have pair : (47,b) ∈ [(41,71),(47,59),(47,83)] := by
      simpa using bmem
    exact two_prime_exclusion (scale:=scale47 b) hu.ne' square balance support hP big hf rfl
      (by decide) (valid47 bmem) (run (47,b) (mem_remaining_small pair))

end OddPerfect.FiveThirds
