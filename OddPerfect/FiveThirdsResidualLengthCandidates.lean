module

public import OddPerfect.FiveThirdsAdditionalLengthFactors
public import OddPerfect.FiveThirdsResidualSlots
public import OddPerfect.FiveThirdsResidualFloorNewRows
public import OddPerfect.FiveThirdsStrippedOutput

/-!
# Excluding the regular two-output lengths at 61

BRANCH_MAP: A1. A stripped prime distinct from the large fifth-root supplier
fills a fifth cofactor position alongside 61 and the two named primes.
The exact interval check for the three free positions excludes the length.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset ResidualSlots

/-- Each of the 22 row lengths is forbidden as a divisor of the length at 61
in the eleven-prime, two-residue 5/3 branch. -/
theorem five_thirds_residual_length_excluded {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) {r : Row} (hr : r ∈ regularRows) :
    ¬r.length ∣ d.factorization 61+1 := by
  by_cases h431 : r.length = 431
  · rw [h431]
    exact five_thirds_ochem_length_excluded hd h hc (r:=(431,2191451797417)) (by decide +kernel)
  by_cases h521 : r.length = 521
  · rw [h521]
    exact five_thirds_ochem_length_excluded hd h hc (r:=(521,1063355791)) (by decide +kernel)
  obtain ⟨v,decomp,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  obtain ⟨s,md,large,_,_,lift,_⟩ := five_thirds_large_eighteenth_lift_of_card_le_eleven hd h hc small
  rw [decomp,Nat.primeFactors_mul (by decide) hv.ne',mem_union] at md
  have ms := md.resolve_left (fun fixed => (show 3^2*13^2 < s from
    (by decide : 3^2*13^2 < 10^32).trans large).not_ge
      (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactors fixed)))
  have card := cofactor_support_card_add_three hv bal decomp
  rw [same]
  intro len
  obtain ⟨q,mq,qr,_,away⟩ := stripped_output hv bal hr len
  exact cofactor_not_dvd hv bal hs (by omega) hr ms large mq
    (ResidualFloor.floor_of_new_row hr h431 h521 (Nat.prime_of_mem_primeFactors mq) qr) (away s lift) len

/-- Prime lengths surviving all tabulated forbidden factors and the regular residual rows. -/
@[expose] def residualLengthCandidates : List ℕ :=
  publishedFactorCandidates.filter (fun n =>
    !(regularRows.map Row.length ++ additionalFactorRows.map Prod.fst).contains n)

theorem five_thirds_sixty_one_length_mem_residual_candidates {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) :
    d.factorization 61+1 ∈ residualLengthCandidates := by
  have no : d.factorization 61+1 ∉ regularRows.map Row.length := by
    intro mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    exact five_thirds_residual_length_excluded hd h hc small hr (eq ▸ dvd_refl _)
  have more : d.factorization 61+1 ∉ additionalFactorRows.map Prod.fst := by
    intro mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    exact five_thirds_additional_factor_excluded hd h hc hr (eq ▸ dvd_refl _)
  exact List.mem_filter.mpr ⟨five_thirds_sixty_one_length_mem_published_candidates hd h hc small, by simp [no,more]⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
theorem residual_candidates_count :
    residualLengthCandidates.length = 357 ∧ 233 ∈ residualLengthCandidates ∧
    11003 ∈ residualLengthCandidates := by decide +kernel

theorem residual_candidates_distinct_prime :
    residualLengthCandidates.Nodup ∧ ∀ n ∈ residualLengthCandidates, Nat.Prime n :=
  ⟨published_factor_candidates_distinct_prime.1.filter _, fun n mem =>
    published_factor_candidates_distinct_prime.2 n (List.mem_filter.mp mem).1⟩

end OddPerfect.FiveThirds
