module

public import OddPerfect.FiveThirdsBoundedExponent
import OddPerfect.LabelProductBound
import OddPerfect.FiveThirdsComponentSize
import all OddPerfect.FiveThirdsPrefixSize

/-!
# Cofactor height from a chosen set of small prime divisors

BRANCH_MAP: A1. Opening a bounded set of prime labels leaves at most two
labels per component minus the size of the chosen set. Each further label
can at most double the exponent in the partial-product bound.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- A product bound on chosen opening labels pays for any other labels
below the same cutoff while preserving the number of remaining doublings. -/
private theorem prefix_with_chosen_labels {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (f : ι → ℕ) {C P k scale : ℕ} (scalePos : 0 < scale) (sub : B ⊆ s)
    (low : ∀ i ∈ B, f i ≤ C) (prod : B.prod f ≤ P) (cut : C ≤ scale*P)
    (pos : 0 < P) (room : s.card-B.card ≤ k)
    (bound : scale*s.prod f ≤ (scale*(s.filter (fun i => f i≤C)).prod f)^(2^(s.filter (fun i => C<f i)).card)) :
    scale*s.prod f ≤ (scale*P)^(2^k) := by
  let F := s.filter (fun i => f i≤C)
  let R := s.filter (fun i => C<f i)
  let T := F \ B
  have inc : B ⊆ F := fun i hi => mem_filter.mpr ⟨sub hi,low i hi⟩
  have count : T.card+R.card ≤ k := by
    have all : F.card+R.card = s.card := by
      simpa only [F,R,not_le] using s.card_filter_add_card_filter_not (fun i => f i≤C)
    have tcard : T.card = F.card-B.card := card_sdiff_of_subset inc
    have le := card_le_card inc
    omega
  have tail : T.prod f ≤ C^T.card := calc
    _ ≤ ∏ _i ∈ T, C := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i hi =>
      (mem_filter.mp (mem_sdiff.mp hi).1).2)
    _ = C^T.card := by simp
  have fold : T.prod f * B.prod f = F.prod f := prod_sdiff inc
  have start : scale*F.prod f ≤ (scale*P)^(2^T.card) := calc
    _ = scale * (T.prod f * B.prod f) := by rw [fold]
    _ ≤ scale * (C^T.card * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul tail prod)
    _ = (scale*P)*C^T.card := by ring
    _ ≤ (scale*P)*(scale*P)^T.card := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cut _)
    _ = (scale*P)^(T.card+1) := (pow_succ' _ _).symm
    _ ≤ (scale*P)^(2^T.card) := Nat.pow_le_pow_right (by positivity) Nat.lt_two_pow_self
  change scale*s.prod f ≤ (scale*F.prod f)^(2^R.card) at bound
  calc
    _ ≤ (scale*F.prod f)^(2^R.card) := bound
    _ ≤ ((scale*P)^(2^T.card))^(2^R.card) := Nat.pow_le_pow_left start _
    _ = (scale*P)^(2^(T.card+R.card)) := by rw [← pow_mul,pow_add]
    _ ≤ (scale*P)^(2^k) := Nat.pow_le_pow_right (by positivity)
      (Nat.pow_le_pow_right (by decide : 0 < 2) count)

/-- Any set of opening primes meeting the cutoff and product bounds gives
a height certificate for the actual cofactor. -/
theorem cofactor_height_from_chosen_primes_of_card_le {v C P k m : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (rank : 0 < m) (small : v.primeFactors.card ≤ m) (B : Finset ℕ) (sub : B ⊆ v.primeFactors)
    (low : ∀ p ∈ B, p ≤ C) (prod : B.prod id ≤ P) (cut : C ≤ (65*(2*m))*P)
    (pos : 0 < P) (room : 2*v.primeFactors.card-B.card ≤ k) :
    (65*(2*m))*v ≤ ((65*(2*m))*P)^(2^k) := by
  let s := PrefixGap.indices v
  let f := PrefixGap.label v
  let A := B.disjSum (∅ : Finset ℕ)
  have asub : A ⊆ s := by
    intro i hi
    cases i with
    | inl p => exact inl_mem_disjSum.mpr (sub (inl_mem_disjSum.mp hi))
    | inr p => exact False.elim (notMem_empty _ (inr_mem_disjSum.mp hi))
  have alow : ∀ i ∈ A, f i ≤ C := by
    intro i hi
    cases i with
    | inl p => exact low p (inl_mem_disjSum.mp hi)
    | inr p => exact False.elim (notMem_empty _ (inr_mem_disjSum.mp hi))
  have aprod : A.prod f ≤ P := by simpa [A,f,PrefixGap.label] using prod
  have sc : s.card = 2*v.primeFactors.card := by simp [s,PrefixGap.indices,two_mul]
  have ac : A.card = B.card := by simp [A]
  have pairs : ∀ i ∈ s, 1 < f i ∧
      (PrefixGap.numer v i = f i ∧ PrefixGap.denom v i = f i-1 ∨
       PrefixGap.numer v i = f i-1 ∧ PrefixGap.denom v i = f i) := by
    intro i hi
    cases i with
    | inl p => exact ⟨(Nat.prime_of_mem_primeFactors (inl_mem_disjSum.mp hi)).one_lt,Or.inl ⟨rfl,rfl⟩⟩
    | inr p => exact ⟨one_lt_pow₀ (Nat.prime_of_mem_primeFactors (inr_mem_disjSum.mp hi)).one_lt
        (Nat.succ_ne_zero _),Or.inr ⟨rfl,rfl⟩⟩
  have bound := product_bound_above_prefix_ratio s f (PrefixGap.numer v) (PrefixGap.denom v)
    (k := 2*m) (u := 61) (v := 65) (M := 65) (by omega) (by omega) (by decide) (by decide) (by decide)
    (PrefixGap.full hv h) pairs (PrefixGap.gap hv h) C
  have labels := prefix_with_chosen_labels (k := k) s A f (by positivity) asub alow aprod cut pos (by rwa [sc,ac]) bound
  have positive : 0 < v.primeFactors.prod id := prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have powers : v ≤ v.primeFactors.prod (fun p => p^(v.factorization p+1)) := calc
    v = v.primeFactors.prod (fun p => p^v.factorization p) := Nat.prod_primeFactors_pow_factorization hv.ne'
    _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp =>
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (Nat.le_succ _))
  have pbound : v ≤ s.prod f := by
    simpa [s,f,PrefixGap.indices,PrefixGap.label] using powers.trans (Nat.le_mul_of_pos_left _ positive)
  exact (Nat.mul_le_mul_left (65*(2*m)) pbound).trans labels

/-- The chosen-prime height bound specialized to at most eight cofactor primes. -/
theorem cofactor_height_from_chosen_primes {v C P k : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (small : v.primeFactors.card ≤ 8) (B : Finset ℕ) (sub : B ⊆ v.primeFactors)
    (low : ∀ p ∈ B, p ≤ C) (prod : B.prod id ≤ P) (cut : C ≤ 1040*P)
    (pos : 0 < P) (room : 2*v.primeFactors.card-B.card ≤ k) :
    1040*v ≤ (1040*P)^(2^k) :=
  cofactor_height_from_chosen_primes_of_card_le (m := 8) hv h (by decide) small B sub low prod cut pos room

set_option exponentiation.threshold 23000 in
/-- A height bound strictly below this explicit comparison excludes the
next residue-four exponent 11062 and all subsequent exponents. -/
theorem cofactor_exponent_le_11056_of_height {v B : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (height : 1040*v ≤ B)
    (cap : B < 16*(61:ℕ)^(2*11062)) : v.factorization 61 ≤ 11056 := by
  have mem : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩
  have square := Nat.mul_le_mul_left 16 (cofactor_component_square_le hv h mem)
  rw [← Nat.mul_assoc] at square
  have upper := (square.trans height).trans_lt cap
  have below : v.factorization 61 < 11062 := by
    by_contra! large
    exact upper.not_ge (Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_right (by decide : 0 < 61) (Nat.mul_le_mul_left 2 large)))
  have rem := sixty_one_exponent_mod_six hv h hs
  omega

/-- Seven cofactor primes already leave only twelve label doublings after
61 and a second opening prime at most 200. -/
theorem cofactor_exponent_le_11056_of_card_le_seven {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (small : v.primeFactors.card ≤ 7) :
    v.factorization 61 ≤ 11056 := by
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩
  obtain ⟨a,ha,low⟩ := second_small_base hv h (by omega) h61
  obtain ⟨ne,mem⟩ := mem_erase.mp ha
  have sub : ({61,a} : Finset ℕ) ⊆ v.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | tail
    · exact h61
    · exact (mem_singleton.mp tail) ▸ mem
  have cut : ∀ p ∈ ({61,a} : Finset ℕ), p ≤ 200 := by simp [low]
  have card : ({61,a} : Finset ℕ).card = 2 := by simp [ne.symm]
  have prod : ({61,a} : Finset ℕ).prod id ≤ 61*200 := by
    rw [prod_insert (by simpa using ne.symm),prod_singleton]
    exact Nat.mul_le_mul_left 61 low
  apply cofactor_exponent_le_11056_of_height hv h hs
    (cofactor_height_from_chosen_primes (k := 12) hv h (by omega) _ sub cut prod (by decide) (by decide) (by omega))
  decide +kernel

end OddPerfect.FiveThirds
