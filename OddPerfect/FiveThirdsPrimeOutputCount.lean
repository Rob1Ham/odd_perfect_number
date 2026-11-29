module

public import OddPerfect.FiveThirdsPrimeLength

/-!
# Counting simultaneous prime outputs from the exponent length at 61

BRANCH_MAP: A1. Distinct matched indices in the certified table require
distinct prime divisors congruent to one modulo three. The prime 61 gives
one further divisor in the same residue class.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem distinct_outputs : (PrimeLengthSieve.rows.map Prod.snd).Nodup := by decide +kernel

/-- In every positive cofactor of abundancy 65/61, the number of prime
divisors congruent to one modulo three is at least one plus the number of
certified indices dividing the actual length at 61. -/
theorem cofactor_sixty_one_sieve_residue_count {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v) :
    (PrimeLengthSieve.rows.filter (fun r => decide (r.1 ∣ v.factorization 61+1))).length + 1 ≤
      (v.primeFactors.filter (fun p => p%3=1)).card := by
  let hits := PrimeLengthSieve.rows.filter (fun r => decide (r.1 ∣ v.factorization 61+1))
  let outputs := (hits.map Prod.snd).toFinset
  have sublist : hits.Sublist PrimeLengthSieve.rows := List.filter_sublist
  have noDup := (sublist.map Prod.snd).nodup distinct_outputs
  have count : outputs.card = hits.length := (List.toFinset_card_of_nodup noDup).trans (List.length_map _)
  have actual {q : ℕ} (hq : q ∈ outputs) : q ∈ v.primeFactors ∧ q%3=1 ∧ 65<q := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨row,hit⟩ := List.mem_filter.mp hr
    obtain ⟨_,_,large,res,_⟩ := PrimeLengthSieve.row_checked row
    exact ⟨cofactor_sixty_one_sieve_forces_prime hv h row (of_decide_eq_true hit),res,large⟩
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv h).2.2.2, hv.ne'⟩
  have fresh : 61 ∉ outputs := fun mem => (by decide : ¬65 < 61) (actual mem).2.2
  have subset : insert 61 outputs ⊆ v.primeFactors.filter (fun p => p%3=1) := by
    intro p hp
    rcases mem_insert.mp hp with rfl | out
    · exact mem_filter.mpr ⟨h61,by decide⟩
    · exact mem_filter.mpr ⟨(actual out).1,(actual out).2.1⟩
  change hits.length+1 ≤ _
  rw [← count, ← card_insert_of_notMem fresh]
  exact card_le_card subset

end OddPerfect.FiveThirds
