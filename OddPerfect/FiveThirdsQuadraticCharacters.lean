module

public import OddPerfect.FiveThirdsCharacterRank
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Quadratic characters certify the prime support of residuals

BRANCH_MAP: A1. A negative character value witnesses that a subproduct
is a nonsquare. Witnesses for every nonempty subcollection therefore
force at least as many available prime bases as residuals. The bit-table
form checks the sign at each entry, accounting for primes at which a
symbol vanishes.
-/
public section
namespace OddPerfect.FiveThirds.CharacterRank
open Finset

variable {ι κ : Type*} [DecidableEq ι]

/-- A finite family of multiplicative integer-valued characters separates
the selected residuals whenever each nonempty subcollection has a
negative product of character values in some column. -/
theorem card_le_of_negative_character_rows (I : Finset ι) (f : ι → ℕ) (P : Finset ℕ)
    (support : ∀ i ∈ I, (f i).primeFactors ⊆ P) (C : Finset κ) (χ : κ → ℕ →* ℤ)
    (witness : ∀ T ⊆ I, T.Nonempty → ∃ c ∈ C, (∏ i ∈ T, χ c (f i)) = -1) :
    I.card ≤ P.card := by
  by_contra! rank
  obtain ⟨T,sub,nonempty,x,square⟩ := exists_nonempty_square_subproduct I f P support rank
  obtain ⟨c,_,neg⟩ := witness T sub nonempty
  rw [←map_prod,square,map_mul] at neg
  have pos := mul_self_nonneg (χ c x)
  omega

/-- The Jacobi symbol is a multiplicative integer-valued character of
natural numbers for each fixed denominator. At a prime denominator its
value agrees with the Legendre symbol. -/
def jacobiCharacter (q : ℕ) : ℕ →* ℤ where
  toFun n := jacobiSym (n : ℤ) q
  map_one' := by simp
  map_mul' a b := by rw [Nat.cast_mul,jacobiSym.mul_left]

/-- The witnesses may be supplied directly as Jacobi symbols of the
subproducts. Prime denominators are a specialization of this criterion. -/
theorem card_le_of_negative_jacobi_subproducts (I : Finset ι) (f : ι → ℕ) (P : Finset ℕ)
    (support : ∀ i ∈ I, (f i).primeFactors ⊆ P) (Q : Finset ℕ)
    (witness : ∀ T ⊆ I, T.Nonempty → ∃ q ∈ Q, jacobiSym ((∏ i ∈ T, f i : ℕ) : ℤ) q = -1) :
    I.card ≤ P.card := by
  apply card_le_of_negative_character_rows I f P support Q jacobiCharacter
  intro T sub nonempty
  obtain ⟨q,hq,neg⟩ := witness T sub nonempty
  exact ⟨q,hq,by rw [←map_prod]; exact neg⟩

/-- A negative Legendre symbol at a prime in the finite test set is a
sufficient witness for each nonempty subproduct. -/
theorem card_le_of_negative_legendre_subproducts (I : Finset ι) (f : ι → ℕ) (P : Finset ℕ)
    (support : ∀ i ∈ I, (f i).primeFactors ⊆ P) (Q : Finset ℕ)
    (witness : ∀ T ⊆ I, T.Nonempty → ∃ q ∈ Q, ∃ prime : q.Prime,
      @legendreSym q ⟨prime⟩ ((∏ i ∈ T, f i : ℕ) : ℤ) = -1) : I.card ≤ P.card := by
  apply card_le_of_negative_jacobi_subproducts I f P support Q
  intro T sub nonempty
  obtain ⟨q,hq,prime,neg⟩ := witness T sub nonempty
  let _ : Fact q.Prime := ⟨prime⟩
  exact ⟨q,hq,(jacobiSym.legendreSym.to_jacobiSym q _).symm.trans neg⟩

/-- In particular the union of the actual prime factorizations contains
at least one distinct prime per selected residual. -/
theorem card_le_prime_support_of_jacobi (I : Finset ι) (f : ι → ℕ) (Q : Finset ℕ)
    (witness : ∀ T ⊆ I, T.Nonempty → ∃ q ∈ Q, jacobiSym ((∏ i ∈ T, f i : ℕ) : ℤ) q = -1) :
    I.card ≤ (I.biUnion (fun i => (f i).primeFactors)).card :=
  card_le_of_negative_jacobi_subproducts I f _
    (fun i hi _ hp => mem_biUnion.mpr ⟨i,hi,hp⟩) Q witness

/-- A character bit is true precisely when the supplied row value is −1.
If every nonempty subset has odd parity in some column, the available
prime bases must number at least the residuals. The signed-entry
hypothesis requires both values to be nonzero, as in the external sieve. -/
theorem card_le_of_jacobi_bits (I : Finset ι) (f : ι → ℕ) (P : Finset ℕ)
    (support : ∀ i ∈ I, (f i).primeFactors ⊆ P) (Q : Finset ℕ) (bits : ι → ℕ → Bool)
    (entry : ∀ i ∈ I, ∀ q ∈ Q, jacobiSym (f i : ℤ) q = if bits i q then -1 else 1)
    (witness : ∀ T ⊆ I, T.Nonempty → ∃ q ∈ Q, Odd (T.filter (fun i => bits i q)).card) :
    I.card ≤ P.card := by
  apply card_le_of_negative_character_rows I f P support Q jacobiCharacter
  intro T sub nonempty
  obtain ⟨q,hq,odd⟩ := witness T sub nonempty
  refine ⟨q,hq,?_⟩
  calc
    (∏ i ∈ T, (jacobiCharacter q) (f i)) = ∏ i ∈ T, (if bits i q then (-1 : ℤ) else 1) :=
      prod_congr rfl (fun i hi => entry i (sub hi) q hq)
    _ = (-1 : ℤ) ^ (T.filter (fun i => bits i q)).card := by rw [←prod_filter,prod_const]
    _ = -1 := odd.neg_one_pow

/-- The finite set of nonempty selections that have even parity in every
column. Its emptiness is a directly decidable certificate. -/
@[expose] def undetectedSubsets (I : Finset ι) (Q : Finset ℕ) (bits : ι → ℕ → Bool) :
    Finset (Finset ι) := (I.powerset.erase ∅).filter (fun T =>
      ∀ q ∈ Q, (T.filter (fun i => bits i q)).card % 2 = 0)

/-- The finite bit-table test and the verified character values together
certify the lower bound on prime support. -/
theorem card_le_of_jacobi_bit_certificate (I : Finset ι) (f : ι → ℕ) (P : Finset ℕ)
    (support : ∀ i ∈ I, (f i).primeFactors ⊆ P) (Q : Finset ℕ) (bits : ι → ℕ → Bool)
    (entry : ∀ i ∈ I, ∀ q ∈ Q, jacobiSym (f i : ℤ) q = if bits i q then -1 else 1)
    (complete : undetectedSubsets I Q bits = ∅) : I.card ≤ P.card := by
  apply card_le_of_jacobi_bits I f P support Q bits entry
  intro T sub nonempty
  by_contra! none
  have mem : T ∈ undetectedSubsets I Q bits := mem_filter.mpr
    ⟨mem_erase.mpr ⟨nonempty.ne_empty,mem_powerset.mpr sub⟩,fun q hq => Nat.even_iff.mp (none q hq)⟩
  simp [complete] at mem

end OddPerfect.FiveThirds.CharacterRank
