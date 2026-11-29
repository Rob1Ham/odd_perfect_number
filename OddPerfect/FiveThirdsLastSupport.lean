module

public import OddPerfect.FiveThirdsJointSupply
public import OddPerfect.FiveThirdsSupplierBudget
public import OddPerfect.FiveThirdsIntervalInput

/-!
# The one seven-prime support left by the coarse abundancy bounds

BRANCH_MAP: A1.
Closure: the last free prime would be the unique possible supplier of both 13
and 61, but two further primes in class 14 modulo 39 are needed.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- Uniform in the remaining large prime and in every exponent. -/
theorem residual_not_last_seven_support {u P : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) :
    freeBases u P ≠ [29,251,5231,5792789] := by
  intro heq
  let listed : Finset ℕ := {29,251,5231,5792789}
  have cover {p : ℕ} (hp : p ∈ u.primeFactors) (h1 : p≠131) (h2 : p≠21491) :
      p = P ∨ p ∈ listed := by
    by_cases he : p=P
    · exact .inl he
    have hmem := mem_freeBases.mpr ⟨hp,h1,h2,he⟩
    rw [heq] at hmem
    exact .inr (by simpa [listed] using hmem)
  have localTests : ∀ p ∈ listed, p%13 ≠ 1 ∧ p%39 ≠ 14 ∧
      ¬61 ∣ p-1 ∧ ¬61 ∣ p^5-1 := by decide +kernel
  have avoid {q : ℕ} (hq : q.Prime) (hr : q%3=1) : ¬q ∣ u := by
    intro hd
    have := hs _ (Nat.mem_primeFactors.mpr ⟨hq,hd,hu⟩)
    omega
  obtain ⟨hone,hsix⟩ := residual_external_suppliers hu (avoid (by decide) (by decide))
    (avoid (by decide) (by decide)) h hs
  obtain ⟨s,⟨hsu,hs1,hs2,hsupply⟩,_⟩ := hone
  obtain ⟨t,htu,ht1,ht2,htsupply⟩ := hsix
  have hseq : s=P := (cover hsu hs1 hs2).resolve_right (fun hm => (localTests s hm).1
    ((residual_supplier_lengths hu hsq h hs hsu).1 hsupply).1)
  have hteq : t=P := by
    apply (cover htu ht1 ht2).resolve_right
    intro hm
    have prime := Nat.prime_of_mem_primeFactors htu
    have he := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq t prime)
    have htwo := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ u.factorization t+1)
    have hthree := Nat.prime_three.coprime_iff_not_dvd.mpr (three_not_dvd_residual_length hu h hs htu)
    have hweight := sixty_one_component_weight prime ((htwo.mul_left htwo).mul_left hthree)
    simp only [sixtyOneWeight,(localTests t hm).2.2.1,(localTests t hm).2.2.2,
      and_false,ite_false] at hweight
    have hpos := (by decide : Nat.Prime 61).factorization_pos_of_dvd
      (sigma_pos 1 _ (pow_ne_zero _ prime.ne_zero)).ne' htsupply
    omega
  subst s; subst t
  have hsub : (u.primeFactors.filter (fun p => p%39=14)) ⊆ {131,P} := by
    intro q hq
    obtain ⟨hm,hr⟩ := mem_filter.mp hq
    by_cases hfirst : q=131
    · simp [hfirst]
    have hsecond : q≠21491 := by rintro rfl; contradiction
    exact mem_insert.mpr (.inr (mem_singleton.mpr ((cover hm hfirst hsecond).resolve_right
      (fun hh => (localTests q hh).2.1 hr))))
  have hcard := (card_le_card hsub).trans (card_insert_le 131 {P})
  exact (no_joint_supplier_of_at_most_two hu hsq h hs (by simpa using hcard) hsu hsupply) htsupply

end OddPerfect.FiveThirds
