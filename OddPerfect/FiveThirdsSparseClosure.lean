module

public import OddPerfect.FiveThirdsSparseShape
public import OddPerfect.FiveThirdsSparseCoreFinite
public import OddPerfect.FiveThirdsSparseBounds
public import OddPerfect.FiveThirdsVariableClosure
import all OddPerfect.FiveThirdsVariableClosure
import all OddPerfect.FiveThirdsThreeHighClosure

/-!
# Additional high exponents for the exact components 5, 3² and 13²

Rule out at most two additional high exponents in the exact 5, 3², 13² case,
for every exponent at 61.
-/

public section

namespace OddPerfect.FiveThirds

open Finset FiniteThreeHigh

private theorem sq_one (F : Finset ℕ) : 1≤squareIndex F :=
  one_le_prod₀ fun p _ => one_le_componentAbundancy p 2

/-- Separate the possible single small square from the product of the remaining squares. -/
private theorem small_and_tail {h : ℕ} (F : Finset ℕ) (B : ℚ)
    (row : ∀ x∈F, x≤10000 → (h,x)∈sparseRows)
    (bound : ∀ t⊆F, (∀ x∈t,10000<x) → (∏ x∈t,primeAbundancyLimit x)≤B) :
    squareIndex F≤B ∨ ∃ x, (h,x)∈sparseRows ∧ componentAbundancy x 2≤squareIndex F ∧
      squareIndex F ≤ componentAbundancy x 2*B := by
  by_cases small : ∃ x∈F,x≤10000
  · obtain ⟨x,hx,mx⟩ := small
    have entry := row x hx mx
    have big : ∀ y∈F.erase x,10000<y := by
      intro y hy
      by_contra! hm
      exact (mem_erase.mp hy).1 (sparse_unique (row y (mem_erase.mp hy).2 hm) entry)
    have rem := control_square_product (F.erase x) big (bound _ (erase_subset _ _) big)
    have prodEq := mul_prod_erase F (fun p => componentAbundancy p 2) hx
    change componentAbundancy x 2 * squareIndex (F.erase x) = squareIndex F at prodEq
    rw [←prodEq]
    have posX := zero_le_one.trans (one_le_componentAbundancy x 2)
    exact Or.inr ⟨x,entry,le_mul_of_one_le_right posX (sq_one _),mul_le_mul_of_nonneg_left rem posX⟩
  · push Not at small
    exact Or.inl (control_square_product F small (bound F (by rfl) small))

/-- A core retaining one actual high prime is deficient by a uniform margin
whenever its index fits below the upper endpoint of the complete residual. -/
private theorem core_bound {N h : ℕ} (F E : Finset ℕ) (hh : 29≤h) (he : 4≤N.factorization h)
    (exc : E.card≤1) (row : ∀ x∈F,x≤10000 → (h,x)∈sparseRows)
    (grid : ∀ x∈F,x∉E → ∃ a b : ℕ,x^2+x+1=h^a*61^b)
    (budget : actual N h * squareIndex F ≤ (2950753/2815321:ℚ)) :
    actual N h * squareIndex F ≤ (625/602:ℚ) := by
  have hPos : 1<h := by omega
  have hLim : actual N h≤primeAbundancyLimit h := comp_le_lim hPos
  have hFloor := (componentAbundancy_strictMono (by omega : 0<h)).monotone he
  have actualPos := zero_le_one.trans (one_le_componentAbundancy h (N.factorization h))
  have control := small_and_tail F (1250/1247) row (fun t sub big =>
    sparse_pair_product t E hh exc big (fun x hx => grid x (sub hx)))
  rcases control with empty|⟨x,entry,lo,hi⟩
  · have head := hLim.trans (primeAbundancyLimit_antitone (by decide : 1<29) hh)
    exact (mul_le_mul head empty (zero_le_one.trans (sq_one F)) (by decide +kernel)).trans (by decide +kernel)
  · rcases sparse_core_gap entry with above|below
    · exact (not_lt_of_ge ((mul_le_mul hFloor lo (zero_le_one.trans (one_le_componentAbundancy _ _))
        actualPos).trans budget) above).elim
    · exact (mul_le_mul hLim hi (zero_le_one.trans (sq_one F))
        (actualPos.trans hLim)).trans (by simpa only [mul_assoc] using below)

private theorem removed_bound {N h s : ℕ} (F E : Finset ℕ) (hh : 29≤h) (hs : 78400≤s)
    (exc : E.card≤1) (big : ∀ x∈F,280≤x)
    (grid : ∀ x∈F,x∉E → ∃ a b c : ℕ,x^2+x+1=h^a*61^b*s^(c+1)) :
    actual N s * squareIndex F ≤ primeAbundancyLimit 78400 * (1/(1-1/280-(5/4)*(7/6)/279)) := by
  have limits := sparse_removed_product hh hs F E exc big grid
  have sq : squareIndex F ≤ ∏ x∈F,primeAbundancyLimit x :=
    prod_le_prod₀ (fun p _ => zero_le_one.trans (one_le_componentAbundancy p 2))
     (fun p hp => comp_le_lim (by have := big p hp; omega))
  have top : actual N s≤primeAbundancyLimit 78400 :=
    (comp_le_lim (by omega : 1<s)).trans (primeAbundancyLimit_antitone (by decide) hs)
  exact mul_le_mul top (sq.trans limits) (zero_le_one.trans (sq_one F)) (by decide +kernel)

/-- A sufficiently large supplier with only 23 as another possible high prime
is also deficient, including when its support has no small square. -/
private theorem big_supplier_bound {p : ℕ} (F E : Finset ℕ) (hp : 78400≤p)
    (res : p%5=1) (exc : E.card≤1) (row : ∀ x∈F,x≤10000 → (p,x)∈sparseRows)
    (grid : ∀ x∈F,x∉E → ∃ a b : ℕ,x^2+x+1=p^a*61^b) :
    primeAbundancyLimit 23 * primeAbundancyLimit p * squareIndex F < (3900/3721:ℚ) := by
  have ctl := small_and_tail F (1000/999) row (fun t sub big =>
    sparse_largePair_product t E hp exc big (fun x hx => grid x (sub hx)))
  have bd : squareIndex F ≤ componentAbundancy 839 2 * (1000/999) := by
    rcases ctl with empty|⟨x,entry,_,high⟩
    · exact empty.trans (le_mul_of_one_le_left (by norm_num) (one_le_componentAbundancy _ _))
    · exact high.trans (mul_le_mul_of_nonneg_right (componentAbundancy_antitone (by decide)
        (large_supplier_square_floor entry hp res) _) (by norm_num))
  have head := mul_le_mul_of_nonneg_left (primeAbundancyLimit_antitone (by decide : 1<78400) hp)
    (by decide +kernel : 0≤primeAbundancyLimit 23)
  exact lt_of_le_of_lt (mul_le_mul head bd (zero_le_one.trans (sq_one F)) (by decide +kernel)) (by decide +kernel)


private theorem pair_large_impossible {N h s : ℕ} (F E : Finset ℕ)
    (hh : 29≤h) (hs : 78400≤s) (he : 4≤N.factorization h) (exc : E.card≤1)
    (row : ∀ x∈F, ¬s∣x^2+x+1 → x≤10000 → (h,x)∈sparseRows)
    (saved : ∀ x∈F, ¬s∣x^2+x+1 → x∉E → ∃ a b : ℕ, x^2+x+1=h^a*61^b)
    (removed : ∀ x∈F, s∣x^2+x+1 → x∉E → ∃ a b c : ℕ,x^2+x+1=h^a*61^b*s^(c+1))
    (idx : (3900/3721:ℚ)<actual N h*actual N s*squareIndex F ∧
      actual N h*actual N s*squareIndex F≤(2950753/2815321:ℚ)) : False := by
  let K := F.filter fun x => ¬s∣x^2+x+1
  let R := F.filter fun x => s∣x^2+x+1
  have split : squareIndex R * squareIndex K = squareIndex F := prod_filter_mul_prod_filter_not _ _ _
  have eq : (actual N h*squareIndex K)*(actual N s*squareIndex R) =
      actual N h*actual N s*squareIndex F := by rw [←split]; ring
  rw [←eq] at idx
  have remaining : 1≤actual N s*squareIndex R :=
    one_le_mul_of_one_le_of_one_le (one_le_componentAbundancy _ _) (sq_one _)
  have corePos : 0≤actual N h*squareIndex K := mul_nonneg (zero_le_one.trans (one_le_componentAbundancy _ _))
    (zero_le_one.trans (sq_one _))
  have budget := (le_mul_of_one_le_right corePos remaining).trans idx.2
  have core := core_bound K E hh he exc (fun x hm => row x (mem_filter.mp hm).1 (mem_filter.mp hm).2)
    (fun x hm => saved x (mem_filter.mp hm).1 (mem_filter.mp hm).2) budget
  have big : ∀ x∈R,280≤x := by
    intro x hm
    have val := Nat.le_of_dvd (Nat.succ_pos _) (mem_filter.mp hm).2
    by_contra! less
    have v := Nat.pow_le_pow_left (by omega : x≤279) 2
    change s≤x^2+x+1 at val
    omega
  have rm := removed_bound (N:=N) R E hh hs exc big
    (fun x hm => removed x (mem_filter.mp hm).1 (mem_filter.mp hm).2)
  have bounded := mul_le_mul core rm (zero_le_one.trans remaining) (by norm_num)
  exact (not_lt_of_ge (idx.1.le.trans bounded)) (by simpa only [mul_assoc] using sparse_removed_gap)


private theorem SparseShape.retained_row {N h k x : ℕ} (s : SparseShape N) (hp : h.Prime) (hh : 23≤h)
    (cov : variableExtraHigh N⊆{h,k}) (hx : x∈sparseSquares N) (keep : ¬k∣x^2+x+1) (small : x≤10000) :
    (h,x)∈sparseRows := by
  obtain ⟨_,res,lf⟩ := s.square hx
  apply sparse_small hp hh (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_sdiff.mp hx).1).1)
    (by omega) small res
  intro q qp hd
  exact s.kept_support cov hx keep (Nat.mem_primeFactors.mpr ⟨qp,hd,Nat.succ_ne_zero _⟩)

private theorem no_thirteen {N x : ℕ} (hx : x∈sparseSquares N) (hn : x∉sparseExceptional N) :
    ¬13∣x^2+x+1 := fun hd => hn (mem_filter.mpr ⟨hx,hd⟩)

private theorem SparseShape.pair_cutoff {N h k : ℕ} (s : SparseShape N) (set : variableExtraHigh N={h,k})
    (distinct : h≠k) (hh : 29≤h) : k<78400 := by
  by_contra! big
  have hm : h∈variableExtraHigh N := set ▸ (show h∈({h,k}:Finset ℕ) by simp)
  have km : k∈variableExtraHigh N := set ▸ (show k∈({h,k}:Finset ℕ) by simp)
  have hprime := Nat.prime_of_mem_primeFactors (mem_filter.mp hm).1
  have kprime := Nat.prime_of_mem_primeFactors (mem_filter.mp km).1
  have ne61 {p : ℕ} (hp : p∈variableExtraHigh N) : p≠61 := fun eq => (mem_filter.mp hp).2.1 (by simp [eq])
  have cov := set.subset
  have idx := variable_index_bounds s.odd s.perfect s.five s.three s.thirteen
  have eq := s.product
  rw [set] at eq
  simp [distinct] at eq
  apply pair_large_impossible (N:=N) (sparseSquares N) (sparseExceptional N) hh big (mem_filter.mp hm).2.2
    s.exceptional_card (fun _ hx => s.retained_row hprime (by omega) cov hx)
    (fun _ hx keep hn => s.kept_grid cov (ne61 hm) hx (no_thirteen hx hn) keep)
    (fun _ hx rem hn => s.removed_grid cov (ne61 hm) (ne61 km) distinct kprime hx (no_thirteen hx hn) rem)
  rwa [←eq] at idx

private theorem SparseShape.single_impossible {N h : ℕ} (s : SparseShape N) (set : variableExtraHigh N={h})
    (hh : 29≤h) : False := by
  have hm : h∈variableExtraHigh N := set ▸ mem_singleton_self _
  have hprime := Nat.prime_of_mem_primeFactors (mem_filter.mp hm).1
  have ne61 : h≠61 := fun eq => (mem_filter.mp hm).2.1 (by simp [eq])
  have cov : variableExtraHigh N⊆{h,23} := by rw [set]; simp
  have idx := variable_index_bounds s.odd s.perfect s.five s.three s.thirteen
  have eq := s.product
  rw [set,prod_singleton] at eq
  rw [←eq] at idx
  have gap := core_bound (sparseSquares N) (sparseExceptional N) hh (mem_filter.mp hm).2.2 s.exceptional_card
    (fun x hx => s.retained_row hprime (by omega) cov hx (sparse_no23_square_sum x))
    (fun x hx hn => s.kept_grid cov ne61 hx (no_thirteen hx hn) (sparse_no23_square_sum x)) idx.2
  exact (not_lt_of_ge (idx.1.le.trans gap)) (by decide +kernel)

private theorem SparseShape.large_supplier_23 {N p : ℕ} (s : SparseShape N) (cov : variableExtraHigh N⊆{p,23})
    (pr : p.Prime) (hp : 78400≤p) (res : p%5=1) : False := by
  have idx := (variable_index_bounds s.odd s.perfect s.five s.three s.thirteen).1
  rw [←s.product] at idx
  have pos : ∀ q∈([23,p]:List ℕ),1<q := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    omega
  have listCov : ∀ q∈variableExtraHigh N,q∈([23,p]:List ℕ) := by
    intro q hq
    have pair := cov hq
    simp only [mem_insert,mem_singleton] at pair
    simp [pair.symm]
  have bound := high_upper_cover (N:=N) [23,p] listCov pos
  have hi : (3900/3721:ℚ)<primeAbundancyLimit 23*primeAbundancyLimit p*squareIndex (sparseSquares N) :=
    idx.trans_le (mul_le_mul_of_nonneg_right (by simpa using bound) (zero_le_one.trans (sq_one _)))
  exact asymm hi (big_supplier_bound (sparseSquares N) (sparseExceptional N) hp res s.exceptional_card
    (fun x hx => s.retained_row pr (by omega) cov hx (sparse_no23_square_sum x))
    (fun x hx hn => s.kept_grid cov (by omega) hx (no_thirteen hx hn) (sparse_no23_square_sum x)))


/-- The two actual remaining high primes are both below 78400. One of them
supplies 5, and its fifth block has the divisibility constraints of SparseSupplier. -/
theorem sparse_bounded_supplier {N : ℕ} (s : SparseShape N) (cap : (variableExtraHigh N).card≤2) :
    ∃ p k : ℕ, SparseSupplier N p k ∧ p<78400 ∧ k<78400 ∧ variableExtraHigh N={p,k} := by
  by_cases length : 5∣N.factorization 61+1
  · have ⟨hp,hq⟩ := five_length_forces_named s.perfect length
    have many : 4≤(variableExtraHigh N).card :=
      variable_sixty_one_forces_four_further_large s.odd s.perfect s.five s.three s.thirteen hp hq
    omega
  obtain ⟨p,k,S⟩ := s.exists_supplier_pair length cap
  rcases S.support with ⟨_,one⟩|⟨_,both⟩
  · exact (s.single_impossible one S.pmin).elim
  have kmax := s.pair_cutoff both S.ne S.pmin
  refine ⟨p,k,S,?_,kmax,both⟩
  by_contra! pbig
  by_cases k23 : k=23
  · subst k
    exact s.large_supplier_23 S.cover S.hp pbig S.p5
  have kmin := S.kmin
  have kprime := S.kp
  have k29 : 29≤k := by
    by_contra! small
    exact (by decide +kernel : ∀ n∈Icc 24 28, ¬Nat.Prime n) k (mem_Icc.mpr ⟨by omega,by omega⟩) kprime
  have swap : variableExtraHigh N={k,p} := both.trans (by ext x; simp [or_comm])
  exact (not_lt_of_ge pbig) (s.pair_cutoff swap S.ne.symm k29)

/-- The sparse core estimates already rule out zero or one fourth-power prime
outside the prefix, independently of the finite fifth-block test. -/
theorem five_thirds_forces_two_further_high {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    2≤(N.primeFactors.filter fun p => p∉({3,5,13,61}:Finset ℕ) ∧ 4≤N.factorization p).card := by
  change 2≤(variableExtraHigh N).card
  by_contra! cap
  obtain ⟨p,k,S,_,_,two⟩ := sparse_bounded_supplier (N:=N) ⟨ho,hN,h5,h3,h13⟩ cap.le
  rw [two] at cap
  simp [S.ne] at cap

/-- Adding the high prime 61 to the further high primes raises their count by one. -/
theorem sparse_include_sixty_one {N n : ℕ} (s : SparseShape N) (base : n≤(variableExtraHigh N).card) :
    n+1≤(N.primeFactors.filter fun p => 4≤N.factorization p).card := by
  have e := variable_sixty_one_ge_four s.odd s.perfect s.five s.three s.thirteen
  have hm : 61∈N.primeFactors := Finsupp.mem_support_iff.mpr (by change N.factorization 61≠0; omega)
  have hn : 61∉variableExtraHigh N := fun h => (mem_filter.mp h).2.1 (by decide)
  have sub : insert 61 (variableExtraHigh N)⊆N.primeFactors.filter (fun p => 4≤N.factorization p) := by
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact mem_filter.mpr ⟨hm,e⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have hi := card_le_card sub
  rw [card_insert_of_notMem hn] at hi
  omega

/-- For every possible exponent at 61, the three exact components force
at least three distinct prime fourth powers in N. -/
theorem five_thirds_forces_three_high {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    3≤(N.primeFactors.filter fun p => 4≤N.factorization p).card :=
  sparse_include_sixty_one (n:=2) ⟨ho,hN,h5,h3,h13⟩ (five_thirds_forces_two_further_high ho hN h5 h3 h13)

end OddPerfect.FiveThirds
