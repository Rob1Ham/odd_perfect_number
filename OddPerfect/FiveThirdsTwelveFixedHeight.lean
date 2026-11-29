module

public import OddPerfect.FiveThirdsRankHeightBound
public import OddPerfect.FiveThirdsSevenSuppliers

/-!
# Exponent lengths on fixed bases among nine cofactor primes

BRANCH_MAP: A1. The compulsory prime 61 and three named primes occupy four
opening labels in the height bound. Adding 3329 occupies a fifth. The
resulting component bounds give finite ranges for the divisor tests without
any assumptions on the exponents or the sizes of the remaining primes.
-/

public section
namespace OddPerfect.FiveThirds.TwelveFixedHeight
open ArithmeticFunction Finset

private abbrev four : Finset ℕ := {61,41,47,2063}
private abbrev five : Finset ℕ := insert 3329 four
private abbrev productFour := 61*41*47*2063
private abbrev productFive := productFour*3329

private theorem four_subset {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (h41 : 41 ∈ v.primeFactors) (h47 : 47 ∈ v.primeFactors) (h2063 : 2063 ∈ v.primeFactors) :
    four ⊆ v.primeFactors := by
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩
  exact insert_subset h61 (insert_subset h41 (insert_subset h47 (singleton_subset_iff.mpr h2063)))

private theorem length_from_height {v p X L : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (member : p ∈ v.primeFactors) (height : 1170*v ≤ X)
    (test : X < 18*p^(2*L)) : v.factorization p + 1 ≤ L := by
  have square := Nat.mul_le_mul_left 18 (cofactor_component_square_le hv h member)
  rw [← Nat.mul_assoc] at square
  have upper := (square.trans height).trans_lt test
  by_contra! over
  have bound := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors member).pos
    (Nat.mul_le_mul_left 2 (show L ≤ v.factorization p by omega))
  exact upper.not_ge (Nat.mul_le_mul_left 18 bound)

/-- For nine cofactor primes, the four opening primes 61, 41, 47 and 2063
leave at most fourteen label doublings. -/
theorem four_base_lengths {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (small : v.primeFactors.card ≤ 9)
    (h41 : 41 ∈ v.primeFactors) (h47 : 47 ∈ v.primeFactors) (h2063 : 2063 ∈ v.primeFactors) :
    v.factorization 41+1 ≤ 58175 ∧ v.factorization 47+1 ≤ 56111 ∧
      v.factorization 2063+1 ≤ 28307 := by
  have card : four.card = 4 := by decide +kernel
  have height := cofactor_height_from_chosen_primes_of_card_le
    (m:=9) (C:=2063) (P:=productFour) (k:=14) hv h (by decide) small four
    (four_subset hv h h41 h47 h2063) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by rw [card]; omega)
  exact ⟨length_from_height hv h h41 height (by decide +kernel),
    length_from_height hv h h47 height (by decide +kernel),
    length_from_height hv h h2063 height (by decide +kernel)⟩

/-- Adding 3329 reduces the remaining number of doublings to thirteen. -/
theorem five_base_lengths {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (small : v.primeFactors.card ≤ 9)
    (h41 : 41 ∈ v.primeFactors) (h47 : 47 ∈ v.primeFactors)
    (h2063 : 2063 ∈ v.primeFactors) (h3329 : 3329 ∈ v.primeFactors) :
    v.factorization 41+1 ≤ 38033 ∧ v.factorization 47+1 ≤ 36684 ∧
      v.factorization 2063+1 ≤ 18507 ∧ v.factorization 3329+1 ≤ 17415 := by
  have card : five.card = 5 := by decide +kernel
  have height := cofactor_height_from_chosen_primes_of_card_le
    (m:=9) (C:=3329) (P:=productFive) (k:=13) hv h (by decide) small five
    (insert_subset h3329 (four_subset hv h h41 h47 h2063)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by rw [card]; omega)
  exact ⟨length_from_height hv h h41 height (by decide +kernel),
    length_from_height hv h h47 height (by decide +kernel),
    length_from_height hv h h2063 height (by decide +kernel),
    length_from_height hv h h3329 height (by decide +kernel)⟩

private theorem witness_cofactor {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 12) :
    ∃ v, 0 < v ∧ 61*sigma 1 v=65*v ∧ v.primeFactors.card ≤ 9 ∧
      ∀ p, p ∈ d.primeFactors → ¬p ∣ 3^2*13^2 →
        p ∈ v.primeFactors ∧ d.factorization p = v.factorization p := by
  obtain ⟨v,decomp,hv,bal,_,_⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have card := cofactor_support_card_add_three hv bal decomp
  refine ⟨v,hv,bal,by omega,?_⟩
  intro p member cop
  rw [decomp,Nat.primeFactors_mul (by decide) hv.ne',mem_union] at member
  refine ⟨member.resolve_left (fun tiny => cop (Nat.dvd_of_mem_primeFactors tiny)),?_⟩
  rw [decomp,Nat.factorization_mul (by decide) hv.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd cop,zero_add]

/-- The same three length bounds in the original two-residue witness with
at most twelve primes in 5d. -/
theorem witness_four_base_lengths {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 12)
    (h41 : 41 ∈ d.primeFactors) (h47 : 47 ∈ d.primeFactors) (h2063 : 2063 ∈ d.primeFactors) :
    d.factorization 41+1 ≤ 58175 ∧ d.factorization 47+1 ≤ 56111 ∧
      d.factorization 2063+1 ≤ 28307 := by
  obtain ⟨v,hv,bal,room,transfer⟩ := witness_cofactor hd h hc small
  obtain ⟨m41,e41⟩ := transfer 41 h41 (by decide)
  obtain ⟨m47,e47⟩ := transfer 47 h47 (by decide)
  obtain ⟨m2063,e2063⟩ := transfer 2063 h2063 (by decide)
  rw [e41,e47,e2063]
  exact four_base_lengths hv bal room m41 m47 m2063

/-- Four length bounds in the original witness when 3329 also occurs. -/
theorem witness_five_base_lengths {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 12)
    (h41 : 41 ∈ d.primeFactors) (h47 : 47 ∈ d.primeFactors)
    (h2063 : 2063 ∈ d.primeFactors) (h3329 : 3329 ∈ d.primeFactors) :
    d.factorization 41+1 ≤ 38033 ∧ d.factorization 47+1 ≤ 36684 ∧
      d.factorization 2063+1 ≤ 18507 ∧ d.factorization 3329+1 ≤ 17415 := by
  obtain ⟨v,hv,bal,room,transfer⟩ := witness_cofactor hd h hc small
  obtain ⟨m41,e41⟩ := transfer 41 h41 (by decide)
  obtain ⟨m47,e47⟩ := transfer 47 h47 (by decide)
  obtain ⟨m2063,e2063⟩ := transfer 2063 h2063 (by decide)
  obtain ⟨m3329,e3329⟩ := transfer 3329 h3329 (by decide)
  rw [e41,e47,e2063,e3329]
  exact five_base_lengths hv bal room m41 m47 m2063 m3329

end OddPerfect.FiveThirds.TwelveFixedHeight
