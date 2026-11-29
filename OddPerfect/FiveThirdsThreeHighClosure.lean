module

public import OddPerfect.FiveThirdsThreeHighShape
public import OddPerfect.FiveThirdsSquareGridBound
public import OddPerfect.FiveThirdsThreeHighSmall
public import OddPerfect.FiveThirdsPrefixWindow

/-!
# Four further large components in Cohen's exact fourth-power case

BRANCH_MAP: ROOT. Closure: rule out every odd perfect candidate with the exact
5, 3², 13², 61⁴ prefix and only three further exponents at least four,
uniformly in all primes and exponents.
-/

public section

namespace OddPerfect.FiveThirds

open Finset

private abbrev requiredIndex : ℚ := 2950753/2815321
private abbrev upperKnown (h : ℕ) : ℚ :=
  primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
    primeAbundancyLimit 17293 * primeAbundancyLimit h
private abbrev lowerKnown (h : ℕ) : ℚ :=
  componentAbundancy 131 2 * componentAbundancy 21491 4 * componentAbundancy h 4

private theorem comp_le_lim {p e : ℕ} (hp : 1<p) :
    componentAbundancy p e ≤ primeAbundancyLimit p := by
  simpa [primeAbundancyLimit,Nat.cast_sub hp.le] using (componentAbundancy_lt_limit hp e).le

private theorem lim_ge_one {p : ℕ} (hp : 1<p) : 1 ≤ primeAbundancyLimit p :=
  (one_le_componentAbundancy p 0).trans (comp_le_lim hp)

private theorem split_known {u k h : ℕ} {tail : ℚ} (tpos : 0≤tail)
    (branch : (k=131 ∧ 4≤u.factorization 131) ∨ (k=17293 ∧ u.factorization 131=2))
    (e21491 : 4≤u.factorization 21491) (eh : 4≤u.factorization h) (hh : 29≤h)
    (idx : (if k=131 then 1 else componentAbundancy 131 2) *
      componentAbundancy 21491 (u.factorization 21491) * componentAbundancy k (u.factorization k) *
      componentAbundancy h (u.factorization h) * tail = requiredIndex) :
    lowerKnown h*tail≤requiredIndex ∧ requiredIndex≤upperKnown h*tail := by
  let f (p : ℕ) := componentAbundancy p (u.factorization p)
  let other := if k=131 then (1:ℚ) else f k
  have exactProduct : f 131 * f 21491 * other * f h * tail = requiredIndex := by
    rcases branch with ⟨rfl,_⟩ | ⟨rfl,he⟩
    · simpa [f,other,mul_assoc,mul_comm,mul_left_comm] using idx
    · simpa [f,other,he] using idx
  have low {p e : ℕ} (pos : 0<p) (floor : e≤u.factorization p) :
      1≤componentAbundancy p e ∧ componentAbundancy p e≤f p :=
    ⟨one_le_componentAbundancy _ _,(componentAbundancy_strictMono pos).monotone floor⟩
  have high {p : ℕ} (pos : 1<p) : 1≤f p ∧ f p≤primeAbundancyLimit p :=
    ⟨one_le_componentAbundancy _ _,comp_le_lim pos⟩
  have otherBound : 1≤other ∧ other≤primeAbundancyLimit 17293 := by
    rcases branch with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · simpa [other] using lim_ge_one (by decide : 1<17293)
    · simpa [other] using high (by decide : 1<17293)
  have lo := prefix_product_bound (prefix_product_bound (prefix_product_bound
    (low (by decide : 0<131) (by rcases branch with b|b <;> omega : 2≤u.factorization 131))
    (low (by decide : 0<21491) e21491)) ⟨le_rfl,otherBound.1⟩) (low (by omega : 0<h) eh)
  have hi := prefix_product_bound (prefix_product_bound (prefix_product_bound
    (high (by decide : 1<131)) (high (by decide : 1<21491))) otherBound) (high (by omega : 1<h))
  exact ⟨(mul_le_mul_of_nonneg_right (by simpa only [mul_one] using lo.2) tpos).trans_eq exactProduct,
    exactProduct.symm.trans_le (mul_le_mul_of_nonneg_right hi.2 tpos)⟩

/-- At most one of the free squares is small. Its actual component index and
the uniform product bound for the large squares leave the target outside the
permitted interval, including when there is no small square. -/
private theorem exclude_from_free_bounds {h : ℕ} (F : Finset ℕ)
    (fixed : lowerKnown h * (∏ p∈F,componentAbundancy p 2) ≤ requiredIndex ∧
      requiredIndex ≤ upperKnown h * (∏ p∈F,componentAbundancy p 2))
    (large : ∀ (s : Finset ℕ), s⊆F → (∀ x∈s,10000<x) →
      (∏ x∈s,primeAbundancyLimit x) ≤ (1000:ℚ)/997)
    (oneSmall : ∀ x∈F, x≤10000 → ∀ y∈F, y≤10000 → x=y)
    (emptyGap : upperKnown h * (1000/997) < requiredIndex)
    (smallGap : ∀ x∈F, x≤10000 → requiredIndex < lowerKnown h * componentAbundancy x 2 ∨
      upperKnown h * componentAbundancy x 2 * (1000/997) < requiredIndex) : False := by
  let f (x : ℕ) := componentAbundancy x 2
  have fn (p : ℕ) : 0≤f p := zero_le_one.trans (one_le_componentAbundancy _ _)
  have lowPos : 0≤lowerKnown h := mul_nonneg
    (mul_nonneg (zero_le_one.trans (one_le_componentAbundancy _ _))
      (zero_le_one.trans (one_le_componentAbundancy _ _)))
    (zero_le_one.trans (one_le_componentAbundancy _ _))
  have nonnegLimit (p : ℕ) : 0≤primeAbundancyLimit p :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have uppPos : 0≤upperKnown h :=
    mul_nonneg (mul_nonneg (mul_nonneg (nonnegLimit _) (nonnegLimit _)) (nonnegLimit _)) (nonnegLimit _)
  have productBound (s : Finset ℕ) (sub : s⊆F) (big : ∀ x∈s,10000<x) :
      (∏ x∈s,f x) ≤ (1000:ℚ)/997 :=
    (prod_le_prod₀ (fun p _ => fn p) (fun p hp => comp_le_lim (by have := big p hp; omega))).trans
      (large s sub big)
  by_cases small : ∃ x∈F, x≤10000
  · obtain ⟨x,hx,hsmall⟩ := small
    have big : ∀ y∈F.erase x,10000<y := by
      intro y hy
      by_contra! hh
      exact (mem_erase.mp hy).1 (oneSmall y (mem_erase.mp hy).2 hh x hx hsmall)
    have Tlo : (1:ℚ) ≤ ∏ y∈F.erase x,f y := one_le_prod₀ (fun p _ => one_le_componentAbundancy p 2)
    have Thi := productBound (F.erase x) (erase_subset _ _) big
    have splitF := mul_prod_erase F f hx
    rcases smallGap x hx hsmall with excess|deficit
    · have leF : f x ≤ ∏ p∈F,f p := by
        calc
          f x = f x*1 := (mul_one _).symm
          _ ≤ f x * ∏ y∈F.erase x,f y := mul_le_mul_of_nonneg_left Tlo (fn x)
          _ = _ := splitF
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left leF lowPos |>.trans fixed.1)) excess
    · have actual : requiredIndex ≤ upperKnown h * (∏ p∈F,f p) := fixed.2
      rw [←splitF] at actual
      have ub : requiredIndex ≤ upperKnown h * f x * (1000/997) := by
        rw [mul_assoc]
        exact actual.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Thi (fn x)) uppPos)
      exact (not_lt_of_ge ub) deficit
  · push Not at small
    exact (not_lt_of_ge (fixed.2.trans (mul_le_mul_of_nonneg_left
      (productBound F (by rfl) small) uppPos))) emptyGap


private theorem impossible_shape {N u k h : ℕ} (s : ThreeHighShape N u k h) : False := by
  let F := threeHighFree u k h
  have floor {p : ℕ} (hp : p∈({21491,k,h}:Finset ℕ)) : 4≤u.factorization p := by
    have hm : p∈u.primeFactors.filter (fun q => 4≤u.factorization q) := s.highSupport ▸ hp
    have ⟨_,floor⟩ := mem_filter.mp hm
    exact floor
  have fixed := split_known (prod_nonneg (s:=F) (f:=fun x => componentAbundancy x 2)
    (fun x _ => zero_le_one.trans (one_le_componentAbundancy _ _))) s.branch
    (floor (by simp)) (floor (by simp)) s.hGe s.residual_product
  have row (x : ℕ) (hx : x∈F) (hmax : x≤10000) : (h,x)∈FiniteThreeHigh.rows := by
    obtain ⟨inU,other⟩ := mem_sdiff.mp hx
    obtain ⟨i,j,c,d,_,_,_,hg⟩ := s.square_grid hx
    apply FiniteThreeHigh.small_mem s.hPrime (Nat.prime_of_mem_primeFactors inU)
      (s.lower x inU) hmax (s.free_square hx).2 _ ⟨i,j,c,d,hg⟩
    rintro rfl
    exact other (by simp)
  refine exclude_from_free_bounds F fixed ?_ ?_ (FiniteThreeHigh.no_small_gap s.hGe) ?_
  · intro t sub big
    apply square_grid_large_product_bound t (threeHighExceptional u k h) s.hGe s.exceptional_card big
    intro x hx regular
    obtain ⟨c,d,_,grid⟩ := s.regular_grid (sub hx) regular
    exact ⟨c,d,grid⟩
  · intro x hx mx y hy my
    exact FiniteThreeHigh.small_unique (row x hx mx) (row y hy my)
  · intro x hx mx
    exact FiniteThreeHigh.row_gap (row x hx mx)

/-- With exactly the components 5, 3², 13² and 61⁴, there are at least four further
primes of exponent at least four, regardless of the size of the square tail
or of any other prime or exponent. -/
theorem sixty_one_four_forces_four_further_large {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (h61 : N.factorization 61=4) :
    4≤(N.primeFactors.filter fun p => p∉({3,5,13,61}:Finset ℕ) ∧ 4≤N.factorization p).card := by
  by_contra! cap
  obtain ⟨u,k,h,s⟩ := exists_threeHighShape ho hN h5 h3 h13 h61 (by omega)
  exact impossible_shape s

/-- Counting the specified prime 61, the exact prefix forces at least five
distinct primes whose fourth powers divide the odd perfect number. -/
theorem sixty_one_four_forces_five_large {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (h61 : N.factorization 61=4) :
    5≤(N.primeFactors.filter fun p => 4≤N.factorization p).card := by
  let S := N.primeFactors.filter fun p => p∉({3,5,13,61}:Finset ℕ) ∧ 4≤N.factorization p
  have lower : 4≤S.card := sixty_one_four_forces_four_further_large ho hN h5 h3 h13 h61
  have hnot : 61∉S := fun hx => (mem_filter.mp hx).2.1 (by decide)
  have hm : 61∈N.primeFactors := Finsupp.mem_support_iff.mpr (by
    change N.factorization 61≠0
    omega)
  have sub : insert 61 S ⊆ N.primeFactors.filter (fun p => 4≤N.factorization p) := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hh
    · exact mem_filter.mpr ⟨hm,h61.ge⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hh).1,(mem_filter.mp hh).2.2⟩
  have upper := card_le_card sub
  rw [card_insert_of_notMem hnot] at upper
  omega

end OddPerfect.FiveThirds
