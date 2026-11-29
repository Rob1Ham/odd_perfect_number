module

public import OddPerfect.FiveThirdsSixtyOneFourLarge
import all OddPerfect.FiveThirdsSixtyOneFourLarge
import OddPerfect.SteuerwaldFree

/-!
# Possible high supports when the exponent at 61 varies

BRANCH_MAP: ROOT, exact 5, 3², 13² with 131 and 21491 present. Under a
three-component cap outside these fixed components and 61, all high bases
are determined up to the explicitly optional prime in the high-21491 case.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- The large components beyond the fixed components and 61. -/
@[expose] def variableExtraHigh (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter fun p => p∉({3,5,13,61}:Finset ℕ) ∧ 4≤N.factorization p

/-- The free square bases. In both branches the known 131 and 21491 are
accounted for independently, including when either of them is a square. -/
@[expose] def variableFree (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter fun x => x∉({3,5,13,61,131,21491}:Finset ℕ) ∧ N.factorization x=2

/-- Support data for the two families, including the perfectly valid empty
additional support in the case where 21491 is high. -/
structure VariableShape (N k : ℕ) : Prop where
  odd : Odd N
  perfect : N.Perfect
  five : N.factorization 5=1
  three : N.factorization 3=2
  thirteen : N.factorization 13=2
  sixtyOne : 4≤N.factorization 61
  mem131 : 131∈N.primeFactors
  mem21491 : 21491∈N.primeFactors
  branch : (k=131 ∧ 4≤N.factorization 131) ∨ (k=17293 ∧ N.factorization 131=2)
  memK : k∈variableExtraHigh N
  cases : (N.factorization 21491=2 ∧ variableExtraHigh N={421,1097113,k}) ∨
    (4≤N.factorization 21491 ∧ ∃ R : Finset ℕ, R.card≤1 ∧ Disjoint R {21491,k} ∧
      variableExtraHigh N={21491,k}∪R)

/-- The two shapes use no divisibility assumption on the length at 61. -/
theorem exists_variableShape {N : ℕ} (ho : Odd N) (hN : N.Perfect) (h5 : N.factorization 5=1)
    (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (hd131 : 131∣N) (hd21491 : 21491∣N) (cap : (variableExtraHigh N).card≤3) :
    ∃ k, VariableShape N k := by
  have h131 := Nat.mem_primeFactors.mpr ⟨p131,hd131,hN.2.ne'⟩
  have h21491 := Nat.mem_primeFactors.mpr ⟨p21491,hd21491,hN.2.ne'⟩
  have h61 := target hN (by decide : Nat.Prime 13) h13 p61 (by decide) (by decide)
  have e61 : 4≤N.factorization 61 := by
    have pos := p61.factorization_pos_of_dvd hN.2.ne' (Nat.dvd_of_mem_primeFactors h61)
    have ev := Nat.even_iff.mp (even_away_five ho hN h5 (by decide : 61≠5))
    have hne : N.factorization 61≠2 := fun he =>
      (by decide : 61≠13) ((thirteen_unique_one_mod_three_square hN h5 h3 h13).mp ⟨h61,he,by decide⟩)
    omega
  obtain ⟨k,hk,hcases⟩ : ∃ k∈variableExtraHigh N,
      (k=131 ∧ 4≤N.factorization 131) ∨ (k=17293 ∧ N.factorization 131=2) := by
    by_cases he : N.factorization 131=2
    · have m := target hN p131 he p17293 (by decide) (by decide)
      exact ⟨17293,split_large ho hN h5 h3 h13 m (by decide) (by decide),Or.inr ⟨rfl,he⟩⟩
    · have hm := large_of_not_square ho hN h5 h131 (by decide) he
      exact ⟨131,hm,Or.inl ⟨rfl,(mem_filter.mp hm).2.2⟩⟩
  refine ⟨k,ho,hN,h5,h3,h13,e61,h131,h21491,hcases,hk,?_⟩
  by_cases he : N.factorization 21491=2
  · left
    have m421 := split_large ho hN h5 h3 h13 (target hN p21491 he p421 (by decide) (by decide)) (by decide) (by decide)
    have m109 := split_large ho hN h5 h3 h13 (target hN p21491 he p1097113 (by decide) (by decide)) (by decide) (by decide)
    have sub : ({421,1097113,k}:Finset ℕ)⊆variableExtraHigh N := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨m421,m109,hk⟩
    have card3 : ({421,1097113,k}:Finset ℕ).card=3 := by
      rcases hcases with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    exact ⟨he,(eq_of_subset_of_card_le sub (cap.trans card3.ge)).symm⟩
  · right
    have hm := large_of_not_square ho hN h5 h21491 (by decide) he
    let B : Finset ℕ := {21491,k}
    have sub : B⊆variableExtraHigh N := by
      simp only [B,insert_subset_iff,singleton_subset_iff]
      exact ⟨hm,hk⟩
    have card2 : B.card=2 := by rcases hcases with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    refine ⟨(mem_filter.mp hm).2.2,variableExtraHigh N \ B,?_,sdiff_disjoint,?_⟩
    · rw [card_sdiff_of_subset sub,card2]; omega
    · exact (union_sdiff_of_subset sub).symm

/-- Every residual component outside the named high support has exponent
two and is two modulo three. -/
theorem VariableShape.ordinary {N k p : ℕ} (s : VariableShape N k) (hm : p∈N.primeFactors)
    (hn : p∉({3,5,13,61}:Finset ℕ)) (notHigh : p∉variableExtraHigh N) :
    N.factorization p=2 ∧ p%3=2 := by
  have ne5 : p≠5 := fun he => hn (by simp [he])
  have ev := Nat.even_iff.mp (even_away_five s.odd s.perfect s.five ne5)
  have pp := Nat.prime_of_mem_primeFactors hm
  have pos := pp.factorization_pos_of_dvd s.perfect.2.ne' (Nat.dvd_of_mem_primeFactors hm)
  have less : ¬4≤N.factorization p := fun h => notHigh (mem_filter.mpr ⟨hm,hn,h⟩)
  have he : N.factorization p=2 := by omega
  have hn1 : p%3≠1 := fun hh => hn (by
    have eq := (thirteen_unique_one_mod_three_square s.perfect s.five s.three s.thirteen).mp ⟨hm,he,hh⟩
    simp [eq])
  have hn0 : ¬3∣p := fun hd => hn (by
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hd
    simp [←heq])
  exact ⟨he,by omega⟩

theorem VariableShape.free_square {N k x : ℕ} (s : VariableShape N k) (hx : x∈variableFree N) :
    N.factorization x=2 ∧ x%3=2 := by
  obtain ⟨hm,hn,he⟩ := mem_filter.mp hx
  apply s.ordinary hm _ (fun h => (by omega : ¬4≤N.factorization x) (mem_filter.mp h).2.2)
  simp only [mem_insert,mem_singleton,not_or] at hn ⊢
  tauto

/-- Removing all the high primes and the two known bases from the residual
support leaves exactly the free squares. -/
theorem VariableShape.free_eq_sdiff {N k : ℕ} (s : VariableShape N k) :
    variableFree N=(N.primeFactors \ {3,5,13,61,131,21491}) \ variableExtraHigh N := by
  ext p
  constructor
  · intro hm
    obtain ⟨hn,ha,he⟩ := mem_filter.mp hm
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hn,ha⟩,fun hh => (by omega : ¬4≤N.factorization p) (mem_filter.mp hh).2.2⟩
  · intro hm
    obtain ⟨hbase,hhigh⟩ := mem_sdiff.mp hm
    obtain ⟨hn,ha⟩ := mem_sdiff.mp hbase
    have hf : p∉({3,5,13,61}:Finset ℕ) := by
      simp only [mem_insert,mem_singleton,not_or] at ha ⊢
      tauto
    exact mem_filter.mpr ⟨hn,ha,(s.ordinary hn hf hhigh).1⟩

/-- All possible output factors of a free square, enforcing the residue
one condition on any output absorbed by an unnamed high prime. -/
theorem VariableShape.square_support {N k x q : ℕ} (s : VariableShape N k) (hx : x∈variableFree N)
    (hq : q∈(x^2+x+1).primeFactors) :
    q=13 ∨ q=61 ∨ (q∈variableExtraHigh N ∧ q%3=1) := by
  obtain ⟨he,hr⟩ := s.free_square hx
  have qp := Nat.prime_of_mem_primeFactors hq
  have xd := Nat.dvd_of_mem_primeFactors hq
  have xp := Nat.prime_of_mem_primeFactors (mem_filter.mp hx).1
  have hn3 : ¬3∣x^2+x+1 := by
    have hc : x ≡ 2 [MOD 3] := hr
    have hh := ((hc.pow 2).add hc).add (Nat.ModEq.refl (n:=3) 1)
    exact fun hd => (by decide : ¬3∣2^2+2+1) ((hh.dvd_iff (dvd_refl 3)).mp hd)
  have hres := (prime_dvd_sq_add_self_add_one qp xd).resolve_left (fun eq => hn3 (eq ▸ xd))
  have hm := target s.perfect xp he qp (qp.odd_of_ne_two (by omega)) (by
    simpa [sum_range_succ,add_comm,add_assoc,add_left_comm] using xd)
  by_cases h13 : q=13
  · exact Or.inl h13
  by_cases h61 : q=61
  · exact Or.inr (Or.inl h61)
  have ha : q∉({3,5,13,61}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨by omega,by omega,h13,h61⟩
  exact Or.inr (Or.inr ⟨split_large s.odd s.perfect s.five s.three s.thirteen hm ha hres,hres⟩)

/-- In the high-21491 case the optional set and 17293 are the only output
targets in addition to 13 and 61. The 17293 target requires k=17293. -/
theorem VariableShape.high_square_support {N k x q : ℕ} {R : Finset ℕ} (s : VariableShape N k)
    (hset : variableExtraHigh N={21491,k}∪R) (hx : x∈variableFree N)
    (hq : q∈(x^2+x+1).primeFactors) :
    q=13 ∨ q=61 ∨ (q=17293 ∧ k=17293) ∨ (q∈R ∧ q%3=1) := by
  rcases s.square_support hx hq with h|h|⟨hm,hr⟩ <;> try tauto
  rw [hset] at hm
  simp only [mem_union,mem_insert,mem_singleton] at hm
  have branch := s.branch
  rcases hm with h|h
  · omega
  · tauto

/-- When 21491 is squared, the known primes exhaust all possible output
targets of the entire free-square support. -/
theorem VariableShape.low_square_support {N k x q : ℕ} (s : VariableShape N k)
    (hset : variableExtraHigh N={421,1097113,k}) (hx : x∈variableFree N)
    (hq : q∈(x^2+x+1).primeFactors) :
    q=13 ∨ q=61 ∨ q=421 ∨ q=1097113 ∨ (q=17293 ∧ k=17293) := by
  rcases s.square_support hx hq with h|h|⟨hm,hr⟩ <;> try tauto
  rw [hset] at hm
  simp only [mem_insert,mem_singleton] at hm
  have branch := s.branch
  omega

/-- An actual residual prime outside the free squares belongs to the portion
for which the index product must account explicitly. -/
theorem VariableShape.head_mem {N k p : ℕ} (s : VariableShape N k) (hp : p∈N.primeFactors)
    (hres : p∉({3,5,13,61}:Finset ℕ)) (hfree : p∉variableFree N) :
    p=131 ∨ p=21491 ∨ p∈variableExtraHigh N := by
  by_contra! hh
  have he := (s.ordinary hp hres hh.2.2).1
  apply hfree (mem_filter.mpr ⟨hp,?_,he⟩)
  simp only [mem_insert,mem_singleton,not_or] at hres ⊢
  tauto

private theorem exact_support_product {P : ℕ} {T : Finset ℕ} (hP : P≠0) (hs : P.primeFactors⊆T) :
    P=∏ p∈T,p^(P.factorization p) := by
  calc
    P=∏ p∈P.primeFactors,p^(P.factorization p) := Nat.prod_primeFactors_pow_factorization hP
    _ = _ := by
      apply prod_subset hs
      intro p _ hn
      have hz : P.factorization p=0 := Finsupp.notMem_support_iff.mp hn
      simp [hz]

/-- The three-coordinate output grid in the high-21491 family. When the
optional support is empty a caller may choose a dummy base distinct from
the fixed targets. Its exponent is necessarily zero. -/
theorem VariableShape.high_regular_grid {N k x h : ℕ} {R : Finset ℕ} (s : VariableShape N k)
    (hset : variableExtraHigh N={21491,k}∪R) (hR : R⊆{h})
    (hne61 : h≠61) (hdistinct : k=17293 → h≠17293)
    (hx : x∈variableFree N) (hno : ¬13∣x^2+x+1) :
    ∃ a b d : ℕ, (k=131 → d=0) ∧ (h∉R → a=0) ∧ x^2+x+1=h^a*61^b*17293^d := by
  let P := x^2+x+1
  let v := P.factorization
  have hP : P≠0 := Nat.succ_ne_zero _
  have supp {p : ℕ} (hm : p∈P.primeFactors) :
      p=61 ∨ (p=17293 ∧ k=17293) ∨ p∈R :=
    ((s.high_square_support hset hx hm).resolve_left
      (fun eq => hno (eq ▸ Nat.dvd_of_mem_primeFactors hm))).imp_right
        (fun h => h.imp_right And.left)
  have hz : h∉R → v h=0 := by
    intro nh
    apply Finsupp.notMem_support_iff.mp
    intro hm
    rcases supp hm with he|⟨he,hk⟩|hr
    · exact hne61 he
    · exact hdistinct hk he
    · exact nh hr
  rcases s.branch with ⟨hk,_⟩|⟨hk,_⟩
  · refine ⟨v h,v 61,0,fun _ => rfl,hz,?_⟩
    have sub : P.primeFactors⊆{h,61} := by
      intro p hp
      rcases supp hp with he|⟨_,hf⟩|hr
      · simp [he]
      · omega
      · simp [mem_singleton.mp (hR hr)]
    simpa [hne61, mul_comm, mul_left_comm, mul_assoc] using (exact_support_product hP sub)
  · refine ⟨v h,v 61,v 17293,by omega,hz,?_⟩
    have sub : P.primeFactors⊆{h,61,17293} := by
      intro p hp
      rcases supp hp with he|⟨he,_⟩|hr
      · simp [he]
      · simp [he]
      · simp [mem_singleton.mp (hR hr)]
    simpa [hne61,hdistinct hk,mul_assoc] using (exact_support_product hP sub)

/-- The fixed four-coordinate output grid in the low-21491 family. -/
theorem VariableShape.low_regular_grid {N k x : ℕ} (s : VariableShape N k)
    (hset : variableExtraHigh N={421,1097113,k}) (hx : x∈variableFree N) (hno : ¬13∣x^2+x+1) :
    ∃ b c d e : ℕ, (k=131 → d=0) ∧ x^2+x+1=61^b*421^c*17293^d*1097113^e := by
  let P := x^2+x+1
  let v := P.factorization
  have hP : P≠0 := Nat.succ_ne_zero _
  have supp {p : ℕ} (hm : p∈P.primeFactors) :
      p=61 ∨ p=421 ∨ p=1097113 ∨ (p=17293 ∧ k=17293) :=
    (s.low_square_support hset hx hm).resolve_left (fun eq => hno (eq ▸ Nat.dvd_of_mem_primeFactors hm))
  have sub : P.primeFactors⊆{61,421,17293,1097113} := by
    intro p hp
    simp only [mem_insert,mem_singleton]
    have hs := supp hp
    tauto
  have hz : k=131 → v 17293=0 := by
    intro hk
    apply Finsupp.notMem_support_iff.mp
    intro hm
    have hs := supp hm
    omega
  refine ⟨v 61,v 421,v 17293,v 1097113,hz,?_⟩
  simpa [mul_assoc] using (exact_support_product hP sub)

end OddPerfect.FiveThirds
