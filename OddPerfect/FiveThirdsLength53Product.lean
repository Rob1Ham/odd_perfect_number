module

public import OddPerfect.FiveThirdsFiftyTwoCapacity
public import OddPerfect.TothAbundancy
public import OddPerfect.AbundancyLimit
import Mathlib.Data.Finset.Sort

/-!
# The free prime factors in the length-53 index calculation

BRANCH_MAP: A1.
Closure: An eleven-prime witness with length divisible by 53 at 61 would give
a sorted list of at most three bases satisfying both exact index bounds.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

set_option maxHeartbeats 800000 in
/-- Remove the four forced bases and one further prime above a billion. The
remaining list retains the true exponents and both bounds on the target. -/
theorem length_fifty_three_product_input {v Q : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (fixed : ({61,107,2333,largeLength53Factor} : Finset ℕ) ⊆ v.primeFactors)
    (small : (fiftyTwoOutside v).card ≤ 4) (hq : Q ∈ fiftyTwoOutside v)
    (big : 10^9 < Q) (h29 : 29 ∣ v → 6 ≤ v.factorization 29) :
    ∃ xs : List ℕ, xs.Pairwise (· < ·) ∧ xs.length ≤ 3 ∧
      (∀ p ∈ xs, p%6=5 ∧ p%5≠0 ∧ 4 ≤ v.factorization p ∧ (p=29 → 6 ≤ v.factorization p)) ∧
      let H := fun p => componentAbundancy p (v.factorization p)
      let L := primeAbundancyLimit
      componentAbundancy 61 4 * componentAbundancy 107 4 * componentAbundancy 2333 4 *
        (xs.map H).prod ≤ 65/61 ∧
      (65/61 : ℚ) ≤ L 61 * L 107 * L 2333 * L (10^9) * L (10^9) * (xs.map H).prod := by
  let P := largeLength53Factor
  let S : Finset ℕ := {61,107,2333,P}
  let F := (fiftyTwoOutside v).erase Q
  let f := fun p => componentAbundancy p (v.factorization p)
  have hpQ := mem_filter.mp hq
  have notin : Q ∉ S := hpQ.2
  have parts : v.primeFactors = insert Q S ∪ F := by
    ext p
    simp only [F, fiftyTwoOutside, mem_union, mem_erase, mem_filter]
    change p ∈ v.primeFactors ↔ p ∈ insert Q S ∨ p≠Q ∧ p∈v.primeFactors ∧ p∉S
    rw [mem_insert]
    constructor
    · intro hmem
      by_cases eq : p=Q
      · exact Or.inl (Or.inl eq)
      by_cases mem : p∈S
      · exact Or.inl (Or.inr mem)
      exact Or.inr ⟨eq,hmem,mem⟩
    · rintro ((rfl | hm) | ⟨_,hm,_⟩)
      · exact hpQ.1
      · exact fixed hm
      · exact hm
  have disj : Disjoint (insert Q S) F := by
    apply Finset.disjoint_left.mpr
    intro p hp mem
    obtain ⟨ne,hm⟩ := mem_erase.mp mem
    exact (mem_insert.mp hp).elim ne (mem_filter.mp hm).2
  have sorted : ((F.sort).map f).prod = F.prod f :=
    ((F.sort_perm_toList (· ≤ ·)).map f).prod_eq.trans (prod_map_toList F f)
  have eqn := OddPerfect.Toth.sigma_ratio_product hv
  have ratio : (sigma 1 v : ℚ)/v = 65/61 := by
    apply (div_eq_div_iff (by exact_mod_cast hv.ne') (by norm_num)).mpr
    exact_mod_cast (show sigma 1 v * 61 = 65*v by simpa [Nat.mul_comm 61] using h)
  rw [ratio,parts,prod_union disj,prod_insert notin] at eqn
  have sprod : S.prod f = f 61 * (f 107 * (f 2333 * f P)) := by
    simp only [S, prod_insert (by decide : 61 ∉ ({107,2333,P}:Finset ℕ)),
      prod_insert (by decide : 107 ∉ ({2333,P}:Finset ℕ)),
      prod_insert (by decide : 2333 ∉ ({P}:Finset ℕ)),prod_singleton]
  change (65 / 61 : ℚ) = (f Q * S.prod f) * F.prod f at eqn
  rw [sprod] at eqn
  have exp4 {p} (hp : p∈v.primeFactors) : 4 ≤ v.factorization p := by
    have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hv.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hr := cofactor_exponents_mod_six hv h hs hp
    omega
  refine ⟨F.sort, (sortedLT_sort F).pairwise, ?_, ?_, ?_⟩
  · simp only [length_sort,F]
    have := card_erase_add_one hq
    omega
  · intro p hp
    obtain ⟨_,hout⟩ := mem_erase.mp ((F.mem_sort (· ≤ ·)).mp hp)
    obtain ⟨hm,away⟩ := mem_filter.mp hout
    have cd := (FiveThirdsCofactor.cofactor_shape hv h).2.2.1
    have avoid (r : ℕ) (hr : r.Prime) (hd : r ∣ 2*3*5*13) : ¬ r ∣ p := by
      exact hr.coprime_iff_not_dvd.mp ((cd.coprime_dvd_left hd).coprime_dvd_right (Nat.dvd_of_mem_primeFactors hm))
    have h2 := avoid 2 (by decide) (by decide)
    have h3 := avoid 3 (by decide) (by decide)
    have h5 := avoid 5 (by decide) (by decide)
    have h61 : p≠61 := by rintro rfl; exact away (by simp)
    have hr : p%3≠1 := fun hy => h61 (hs p hm hy)
    exact ⟨by omega,by omega,exp4 hm,by rintro rfl; exact h29 (Nat.dvd_of_mem_primeFactors hm)⟩
  · change componentAbundancy 61 4 * componentAbundancy 107 4 * componentAbundancy 2333 4 *
        ((F.sort).map f).prod ≤ (65/61 : ℚ) ∧ (65/61 : ℚ) ≤
        primeAbundancyLimit 61 * primeAbundancyLimit 107 * primeAbundancyLimit 2333 *
        primeAbundancyLimit (10^9) * primeAbundancyLimit (10^9) * ((F.sort).map f).prod
    rw [sorted,eqn]
    have fn (p) : 0 ≤ f p := zero_le_one.trans (one_le_componentAbundancy _ _)
    have fprod : 0 ≤ F.prod f := prod_nonneg (fun p _ => fn p)
    have floor {p} (hp : p∈S) : componentAbundancy p 4 ≤ f p :=
      (componentAbundancy_strictMono (Nat.prime_of_mem_primeFactors (fixed hp)).pos).monotone (exp4 (fixed hp))
    have ceil {p} (hp : p∈v.primeFactors) : f p ≤ primeAbundancyLimit p := by
      have gt := (Nat.prime_of_mem_primeFactors hp).one_lt
      simpa [f,primeAbundancyLimit,Nat.cast_sub gt.le] using (componentAbundancy_lt_limit gt _).le
    have largeP : 10^9 ≤ P := by change 10^9 ≤ largeLength53Factor; decide
    have upperP := (ceil (fixed (show P∈S by simp [S]))).trans (primeAbundancyLimit_antitone (by decide) largeP)
    have upperQ := (ceil hpQ.1).trans (primeAbundancyLimit_antitone (by decide) big.le)
    have pair {a b c x y z : ℚ} (h₁ : 0 ≤ a ∧ a ≤ b ∧ b ≤ c)
        (h₂ : 0 ≤ x ∧ x ≤ y ∧ y ≤ z) :
        0 ≤ a*x ∧ a*x ≤ b*y ∧ b*y ≤ c*z :=
      ⟨mul_nonneg h₁.1 h₂.1, mul_le_mul h₁.2.1 h₂.2.1 h₂.1 (h₁.1.trans h₁.2.1),
        mul_le_mul h₁.2.2 h₂.2.2 (h₂.1.trans h₂.2.1) (h₁.1.trans (h₁.2.1.trans h₁.2.2))⟩
    have ordinary {p} (hp : p∈S) : 0 ≤ componentAbundancy p 4 ∧
        componentAbundancy p 4 ≤ f p ∧ f p ≤ primeAbundancyLimit p :=
      ⟨zero_le_one.trans (one_le_componentAbundancy _ _), floor hp, ceil (fixed hp)⟩
    have bounds := pair (show (0:ℚ) ≤ 1 ∧ 1 ≤ f Q ∧ f Q ≤ primeAbundancyLimit (10^9)
        from ⟨zero_le_one,one_le_componentAbundancy _ _,upperQ⟩)
      (pair (ordinary (show 61∈S by simp [S]))
      (pair (ordinary (show 107∈S by simp [S]))
      (pair (ordinary (show 2333∈S by simp [S]))
        (show (0:ℚ) ≤ 1 ∧ 1 ≤ f P ∧ f P ≤ primeAbundancyLimit (10^9)
          from ⟨zero_le_one,one_le_componentAbundancy _ _,upperP⟩))))
    constructor
    · apply mul_le_mul_of_nonneg_right _ fprod
      calc
        _ = 1 * (componentAbundancy 61 4 * (componentAbundancy 107 4 * (componentAbundancy 2333 4 * 1))) := by ring
        _ ≤ _ := bounds.2.1
    · apply mul_le_mul_of_nonneg_right _ fprod
      exact bounds.2.2.trans_eq (by ring)

end OddPerfect.FiveThirds
