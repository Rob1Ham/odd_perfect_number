module

public import OddPerfect.FiveThirdsVariableShape
public import OddPerfect.FiveThirdsVariablePrefix
public import OddPerfect.FiveThirdsVariableSmall
public import OddPerfect.FiveThirdsFiniteGeometric
public import OddPerfect.FiveThirdsThreeHighClosure
import all OddPerfect.FiveThirdsThreeHighClosure

/-!
# Fourth-power factors with variable exponent at 61

Rule out at most three further high exponents when 131 and 21491 divide
the number and the components at 5, 3 and 13 are exact.
-/

public section

namespace OddPerfect.FiveThirds

open Finset

private abbrev squareIndex (F : Finset ℕ) := ∏ p∈F, componentAbundancy p 2

private theorem covered_limits (t : Finset ℕ) (l : List ℕ)
    (sub : ∀ p∈t, p∈l) (pos : ∀ p∈l, 1<p) :
    (∏ p∈t,primeAbundancyLimit p) ≤ (l.map primeAbundancyLimit).prod := by
  induction l generalizing t with
  | nil =>
    have emp : t=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using sub x hx)
    simp [emp]
  | cons a l ih =>
    have posA := lim_ge_one (pos a (by simp))
    have posl : ∀ p∈l, 1<p := fun p hp => pos p (by simp [hp])
    simp only [List.map_cons,List.prod_cons]
    by_cases hm : a∈t
    · rw [←mul_prod_erase t _ hm]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans posA)
      apply ih _ _ posl
      intro p hp
      exact (List.mem_cons.mp (sub p (mem_erase.mp hp).2)).resolve_left (mem_erase.mp hp).1
    · have inl : ∀ p∈t, p∈l := by
        intro p hp
        exact (List.mem_cons.mp (sub p hp)).resolve_left (fun e => hm (e ▸ hp))
      have ht := ih t inl posl
      have nonneg : 0≤∏p∈t,primeAbundancyLimit p := prod_nonneg (fun p hp =>
        zero_le_one.trans (lim_ge_one (posl _ (inl _ hp))))
      exact ht.trans (le_mul_of_one_le_left (nonneg.trans ht) posA)

private theorem control_square_product {B : ℚ} (s : Finset ℕ) (big : ∀ p∈s,10000<p)
    (bd : (∏ p∈s,primeAbundancyLimit p)≤B) : squareIndex s≤B :=
  (prod_le_prod₀ (fun p _ => zero_le_one.trans (one_le_componentAbundancy p 2))
    (fun p hp => comp_le_lim (by have := big p hp; omega))).trans bd

private theorem exclude_free_high {h : ℕ} (F E : Finset ℕ) (hh : 29≤h) (exc : E.card≤1)
    (low : lowerKnown h * squareIndex F ≤ (2950753/2815321:ℚ))
    (up : (3900/3721:ℚ) < upperKnown h * squareIndex F)
    (grid : ∀ p∈F,p∉E → ∃ a c d : ℕ, p^2+p+1=h^a*61^c*17293^d)
    (row : ∀ p∈F,p≤10000 → (h,p)∈FiniteThreeHigh.rows) : False := by
  have posL : 0≤lowerKnown h := by
    unfold lowerKnown
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (one_le_componentAbundancy _ _))
      (zero_le_one.trans (one_le_componentAbundancy _ _))) (zero_le_one.trans (one_le_componentAbundancy _ _))
  have posU : 0≤upperKnown h := by
    unfold upperKnown
    exact mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans (lim_ge_one (by decide)))
      (zero_le_one.trans (lim_ge_one (by decide)))) (zero_le_one.trans (lim_ge_one (by decide))))
      (zero_le_one.trans (lim_ge_one (by omega)))
  have large (t : Finset ℕ) (sub : t⊆F) (big : ∀ x∈t,10000<x) :
      squareIndex t ≤ (100000:ℚ)/99617 := control_square_product t big
        (variable_grid3_product t E hh exc big (fun p hp => grid p (sub hp)))
  by_cases small : ∃ x∈F,x≤10000
  · obtain ⟨x,hx,mx⟩ := small
    have entry := row x hx mx
    have big : ∀ y∈F.erase x,10000<y := by
      intro y hy
      by_contra! h
      exact (mem_erase.mp hy).1 (FiniteThreeHigh.small_unique (row y (mem_erase.mp hy).2 h) entry)
    have posX : 0≤componentAbundancy x 2 := zero_le_one.trans (one_le_componentAbundancy _ _)
    have tailLo : 1≤squareIndex (F.erase x) := one_le_prod₀ (fun p _ => one_le_componentAbundancy p 2)
    have tailHi := large (F.erase x) (erase_subset _ _) big
    have prodEq := mul_prod_erase F (fun p => componentAbundancy p 2) hx
    change componentAbundancy x 2 * squareIndex (F.erase x) = squareIndex F at prodEq
    rcases FiniteThreeHigh.variable_row_gap entry with a|b
    · have l : componentAbundancy x 2 ≤ squareIndex F := prodEq ▸ le_mul_of_one_le_right posX tailLo
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left l posL).trans low)) a
    · rw [←prodEq] at up
      have bound := up.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tailHi posX) posU)
      rw [←mul_assoc] at bound
      exact (asymm bound b)
  · push Not at small
    exact (asymm (up.trans_le (mul_le_mul_of_nonneg_left (large F (by rfl) small) posU))
      (FiniteThreeHigh.variable_no_small hh))

private abbrev namedLimit := primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
  primeAbundancyLimit 17293 * primeAbundancyLimit 421 * primeAbundancyLimit 1097113

private theorem exclude_named (F E : Finset ℕ) (exc : E.card≤1) (big : ∀ p∈F,10000<p)
    (up : (3900/3721:ℚ)<namedLimit * squareIndex F)
    (grid : ∀ p∈F,p∉E → ∃ a c d e : ℕ, p^2+p+1=61^a*421^c*17293^d*1097113^e) : False := by
  have tail := control_square_product F big (variable_grid4_product F E exc big grid)
  exact asymm (up.trans_le (mul_le_mul_of_nonneg_left tail (by decide +kernel : 0≤namedLimit)))
    FiniteThreeHigh.named_only_no_small


private abbrev actual (N p : ℕ) := componentAbundancy p (N.factorization p)

private theorem split_square_index {N : ℕ} {D F : Finset ℕ} (sub : F⊆D)
    (sq : ∀ p∈F, N.factorization p=2) :
    (∏ p∈D,actual N p) = (∏ p∈D \ F,actual N p) * squareIndex F := by
  have S : (∏ p∈F, actual N p) = squareIndex F :=
    prod_congr rfl (fun p hp => by simp only [actual,sq p hp])
  rw [←S,prod_sdiff sub]

private theorem high_upper_cover {N : ℕ} {T : Finset ℕ} (l : List ℕ)
    (sub : ∀ p∈T,p∈l) (pos : ∀ p∈l,1<p) :
    (∏ p∈T,actual N p) ≤ (l.map primeAbundancyLimit).prod :=
  (prod_le_prod₀ (fun _p _ => zero_le_one.trans (one_le_componentAbundancy _ _))
    (fun p hp => comp_le_lim (pos _ (sub p hp)))).trans (covered_limits T l sub pos)

private theorem high_lower_triple {N h : ℕ} {T : Finset ℕ}
    (sup : ({131,21491,h}:Finset ℕ)⊆T) (hPrime : h.Prime) (hh : h≠131 ∧ h≠21491)
    (e131 : 2≤N.factorization 131) (e21491 : 4≤N.factorization 21491)
    (eh : 4≤N.factorization h) : lowerKnown h ≤ ∏ p∈T,actual N p := by
  have low {p e : ℕ} (pos : 0<p) (floor : e≤N.factorization p) :
      1≤componentAbundancy p e ∧ componentAbundancy p e≤actual N p :=
    ⟨one_le_componentAbundancy _ _,(componentAbundancy_strictMono pos).monotone floor⟩
  have bd := (prefix_product_bound (prefix_product_bound (low (by decide : 0<131) e131)
    (low (by decide : 0<21491) e21491)) (low hPrime.pos eh)).2
  have arr : (∏ p∈({131,21491,h}:Finset ℕ),actual N p) = actual N 131*actual N 21491*actual N h := by
    simp [hh.1.symm,hh.2.symm,mul_assoc]
  rw [←arr] at bd
  exact bd.trans (prod_le_prod_of_subset_of_one_le₀ sup
    (fun p _ => zero_le_one.trans (one_le_componentAbundancy p _))
    (fun p _ _ => one_le_componentAbundancy p _))


set_option maxHeartbeats 600000 in
private theorem variableShape_impossible {N k : ℕ} (s : VariableShape N k) : False := by
  let F := variableFree N
  let D := variableResidual N
  let T := D \ F
  let E := F.filter fun p => 13∣p^2+p+1
  have sub : F⊆D := by
    intro p hp
    obtain ⟨hn,notIn,_⟩ := mem_filter.mp hp
    apply mem_sdiff.mpr ⟨hn,?_⟩
    simp only [mem_insert,mem_singleton,not_or] at notIn ⊢
    tauto
  have inPrime {p : ℕ} (hp : p∈F) : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have ne131 {p : ℕ} (hp : p∈F) : p≠131 := fun e => (mem_filter.mp hp).2.1 (by simp [e])
  have residue {p : ℕ} (hp : p∈F) : p%3=2 := (s.free_square hp).2
  have minp {p : ℕ} (hp : p∈D) : 29≤p := variable_prime_ge_29 s.odd s.perfect s.five s.three
    s.thirteen (Nat.dvd_of_mem_primeFactors s.mem131) hp
  have exc : E.card≤1 := by
    apply variable_thirteen_sources s.perfect s.three s.thirteen E ((filter_subset _ _).trans sub)
    intro p hp
    obtain ⟨inF,div⟩ := mem_filter.mp hp
    rw [(s.free_square inF).1,ArithmeticFunction.sigma_one_apply_prime_pow (inPrime inF)]
    simpa [sum_range_succ,add_comm,add_left_comm,add_assoc] using div
  have no13 {p : ℕ} (hp : p∈F) (hne : p∉E) : ¬13∣p^2+p+1 :=
    fun hd => hne (mem_filter.mpr ⟨hp,hd⟩)
  have factor_mem {x p : ℕ} (hp : p.Prime) (hd : p∣x^2+x+1) :
      p∈(x^2+x+1).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,Nat.succ_ne_zero _⟩
  have cofactor := variable_index_bounds s.odd s.perfect s.five s.three s.thirteen
  have prodEq : variableIndex N = (∏p∈T, actual N p) * squareIndex F :=
    split_square_index sub (fun p hp => (s.free_square hp).1)
  rw [prodEq] at cofactor
  have tailPos : 0≤squareIndex F := prod_nonneg fun p _ => zero_le_one.trans (one_le_componentAbundancy p 2)
  have greatest (l : List ℕ) (pos : ∀ p∈l,1<p) (base : 131∈l ∧ 21491∈l)
      (covers : ∀ p∈variableExtraHigh N,p∈l) :
      (3900/3721:ℚ) < (l.map primeAbundancyLimit).prod * squareIndex F := by
    apply cofactor.1.trans_le (mul_le_mul_of_nonneg_right (high_upper_cover l ?_ pos) tailPos)
    intro p hp
    obtain ⟨inD,away⟩ := mem_sdiff.mp hp
    obtain ⟨inN,outside⟩ := mem_sdiff.mp inD
    rcases s.head_mem inN outside away with rfl|rfl|high
    · exact base.1
    · exact base.2
    · exact covers p high
  have named (covers : ∀ p∈variableExtraHigh N,p∈([131,21491,17293,421,1097113]:List ℕ))
      (output : ∀ x∈F,∀ p, p.Prime → p∣x^2+x+1 → p∈([13,61,17293,421,1097113]:List ℕ))
      (grid : ∀ x∈F,x∉E → ∃ a b c d : ℕ, x^2+x+1=61^a*421^b*17293^c*1097113^d) : False := by
    apply exclude_named F E exc _ _ grid
    · intro p hp
      by_contra! hsmall
      obtain ⟨q,hq,hd,escaped⟩ := FiniteThreeHigh.small_requires_external (inPrime hp)
        (minp (sub hp)) hsmall (residue hp) (ne131 hp)
      exact escaped (output p hp q hq hd)
    · simpa [namedLimit,mul_assoc] using
        greatest [131,21491,17293,421,1097113] (by decide) (by decide) covers
  have branch := s.branch
  rcases s.cases with ⟨_,lowSet⟩|⟨e21491,R,card,disj,highSet⟩
  · refine named ?_ ?_ ?_
    · intro p hp
      rw [lowSet] at hp
      simp only [mem_insert,mem_singleton] at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · intro x hx p pr hd
      rcases s.low_square_support lowSet hx (factor_mem pr hd) with rfl|rfl|rfl|rfl|⟨rfl,_⟩ <;> decide
    · intro x hx hn
      obtain ⟨a,b,c,d,_,eq⟩ := s.low_regular_grid lowSet hx (no13 hx hn)
      exact ⟨a,b,c,d,eq⟩
  · rcases R.eq_empty_or_nonempty with empty|nonempty
    · subst R
      refine named ?_ ?_ ?_
      · intro p hp
        rw [highSet] at hp
        simp only [union_empty,mem_insert,mem_singleton] at hp
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        omega
      · intro x hx p pr hd
        rcases s.high_square_support highSet hx (factor_mem pr hd) with rfl|rfl|⟨rfl,_⟩|⟨bad,_⟩
        · decide
        · decide
        · decide
        · exact (notMem_empty _ bad).elim
      · intro x hx hn
        obtain ⟨a,b,d,_,az,eq⟩ := s.high_regular_grid (h:=29) highSet (empty_subset _) (by decide)
          (fun _ => by decide) hx (no13 hx hn)
        exact ⟨b,0,d,0,by simpa [az (by simp)] using eq⟩
    · obtain ⟨h,hm⟩ := nonempty
      have single : R⊆{h} := fun q hq => mem_singleton.mpr ((card_le_one.mp card) q hq h hm)
      have high : h∈variableExtraHigh N := highSet ▸ mem_union_right _ hm
      obtain ⟨inN,outside,eh⟩ := mem_filter.mp high
      have hprime := Nat.prime_of_mem_primeFactors inN
      have hres : h∈D := mem_sdiff.mpr ⟨inN,outside⟩
      have hh := minp hres
      have hk : h≠k := fun eq => disjoint_left.mp disj hm (by simp [eq])
      have h2 : h≠21491 := fun eq => disjoint_left.mp disj hm (by simp [eq])
      have h1 : h≠131 := by rintro rfl; omega
      have h61 : h≠61 := fun eq => outside (by simp [eq])
      have headSub : ({131,21491,h}:Finset ℕ)⊆T := by
        intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with hp|hp|hp <;> subst p
        · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨s.mem131,by decide⟩,
            fun a => (mem_filter.mp a).2.1 (by decide)⟩
        · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨s.mem21491,by decide⟩,
            fun a => (mem_filter.mp a).2.1 (by decide)⟩
        · exact mem_sdiff.mpr ⟨hres,fun a => (by omega : N.factorization h≠2) (s.free_square a).1⟩
      refine exclude_free_high F E hh exc ?_ ?_ ?_ ?_
      · have low := high_lower_triple headSub hprime ⟨h1,h2⟩ (by omega) e21491 eh
        exact (mul_le_mul_of_nonneg_right low tailPos).trans cofactor.2
      · have pos : ∀ p∈([131,21491,17293,h]:List ℕ),1<p := by
          intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          omega
        have covers : ∀ p∈variableExtraHigh N,p∈([131,21491,17293,h]:List ℕ) := by
          intro p hp
          rw [highSet] at hp
          rcases mem_union.mp hp with known|hr
          · simp only [mem_insert,mem_singleton] at known
            simp only [List.mem_cons,List.not_mem_nil,or_false]
            omega
          · simp [mem_singleton.mp (single hr)]
        simpa [upperKnown,mul_assoc] using greatest [131,21491,17293,h] pos (by simp) covers
      · intro x hx hn
        obtain ⟨a,b,d,_,_,eq⟩ := s.high_regular_grid highSet single h61 (by omega) hx (no13 hx hn)
        exact ⟨a,b,d,eq⟩
      · intro x hx hmax
        apply FiniteThreeHigh.small_mem_of_support hprime (inPrime hx) (minp (sub hx)) hmax (residue hx) (ne131 hx)
        intro p hp hd
        rcases s.high_square_support highSet hx (factor_mem hp hd) with eq|eq|⟨eq,_⟩|⟨hr,_⟩
        · exact Or.inl eq
        · exact Or.inr (Or.inl eq)
        · exact Or.inr (Or.inr (Or.inl eq))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.mp (single hr))))))

/-- With the exact components 5, 3² and 13², divisibility by 131 and 21491
forces at least four primes of exponent at least four outside 3, 5, 13 and 61. -/
theorem variable_sixty_one_forces_four_further_large {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (h131 : 131∣N) (h21491 : 21491∣N) :
    4≤(N.primeFactors.filter fun p => p∉({3,5,13,61}:Finset ℕ) ∧ 4≤N.factorization p).card := by
  by_contra! cap
  obtain ⟨k,s⟩ := exists_variableShape ho hN h5 h3 h13 h131 h21491 (Nat.le_of_lt_succ cap)
  exact variableShape_impossible s

/-- Including 61, at least five distinct prime fourth powers divide the number. -/
theorem variable_sixty_one_forces_five_large {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (h131 : 131∣N) (h21491 : 21491∣N) :
    5≤(N.primeFactors.filter fun p => 4≤N.factorization p).card := by
  let S := variableExtraHigh N
  have lower : 4≤S.card := variable_sixty_one_forces_four_further_large ho hN h5 h3 h13 h131 h21491
  have h61 := variable_sixty_one_ge_four ho hN h5 h3 h13
  have hnot : 61∉S := fun hx => (mem_filter.mp hx).2.1 (by decide)
  have hm : 61∈N.primeFactors := Finsupp.mem_support_iff.mpr (by change N.factorization 61≠0; omega)
  have sub : insert 61 S ⊆ N.primeFactors.filter (fun p => 4≤N.factorization p) := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hh
    · exact mem_filter.mpr ⟨hm,h61⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hh).1,(mem_filter.mp hh).2.2⟩
  have upper := card_le_card sub
  rw [card_insert_of_notMem hnot] at upper
  omega

/-- Every exponent at 61 whose successor is a multiple of five belongs to
the family in which five prime fourth powers are forced. -/
theorem sixty_one_length_multiple_five_forces_five_large {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (hl : 5∣N.factorization 61+1) : 5≤(N.primeFactors.filter fun p => 4≤N.factorization p).card := by
  obtain ⟨h131,h21491⟩ := five_length_forces_named hN hl
  exact variable_sixty_one_forces_five_large ho hN h5 h3 h13 h131 h21491

end OddPerfect.FiveThirds
