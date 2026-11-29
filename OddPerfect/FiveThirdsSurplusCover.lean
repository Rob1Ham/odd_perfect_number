module

public import OddPerfect.FiveThirdsSurplusTargets
public import OddPerfect.FiveThirdsSurplusPure
import all OddPerfect.FiveThirdsFixedRank

/-!
# Finite cover of the ordinary square bases at small split surplus

BRANCH_MAP: ROOT. Exclude the whole family k−2v≤63 at arbitrary v and E by
bounding the ordinary abundancy from the sizes of its forced recipients and
pure powers. The controlled exceptional sources use the unchosen recipients, the first
thirteen order levels, or the first pure powers. The remaining sources map
injectively to six sequences with explicit lower bounds.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

namespace SurplusCover

private def G (x : ℕ) := x^2+x+1

private theorem G_injective : Function.Injective G := by
  intro x y eq
  change x^2+x+1=y^2+y+1 at eq
  rcases lt_trichotomy x y with lt|same|lt
  · have := Nat.pow_le_pow_left lt.le 2; omega
  · exact same
  · have := Nat.pow_le_pow_left lt.le 2; omega

private abbrev Tag := Sum (Bool×ℕ) (Bool×ℕ)

private def valid {N p : ℕ} (D : SurplusTargets N p) (x : ℕ) : Tag → Prop
  | .inl u => u∈surplusKeys ((N.factorization p+1).factorization 3) ∧ 14≤u.2 ∧ D.target u∣G x
  | .inr u => 2≤u.2 ∧ G x=(if u.1 then 3 else 1)*p^u.2 ∧ 100^u.2≤x

private def label : Tag → Fin 6 × ℕ
  | .inl u => surplusOrderLabel u.1 u.2
  | .inr u => (if u.1 then 5 else 4,u.2-2)

private def decode (z : Fin 6 × ℕ) : Tag :=
  if z.1.val<4 then .inl (decide (2≤z.1.val),14+2*z.2+z.1.val%2)
  else .inr (decide (z.1.val=5),2+z.2)

private theorem label_recovers {N p x : ℕ} {D : SurplusTargets N p} {k : Tag}
    (h : valid D x k) : decode (label k)=k := by
  rcases k with ⟨b,i⟩|⟨b,j⟩
  · have hi := h.2.1
    change 14 ≤ i at hi
    cases b <;> by_cases par : i%2=0 <;> simp [decode,label,surplusOrderLabel,par] <;> omega
  · have hj := h.1
    change 2≤j at hj
    cases b <;> simp [decode,label] <;> omega

private theorem label_size {N p x : ℕ} (c : FiveThirdsSupplierChain N p) {D : SurplusTargets N p}
    {k : Tag} (h : valid D x k) : surplusDenom (label k)≤x := by
  rcases k with u|⟨b,j⟩
  · obtain ⟨hm,hi,dv⟩ := h
    obtain ⟨prime,_,_,_,_,lo,_⟩ := ordinary_facts c (mem_filter.mp (D.mem u hm)).1
    exact surplus_source_floor hi prime lo (D.pred u hm) dv
  · obtain ⟨hj,_,bound⟩ := h
    change 2≤j at hj
    cases b <;> simpa [label,surplusDenom,show 2+(j-2)=j by omega] using bound

private theorem unique_source {N p x y : ℕ} (c : FiveThirdsSupplierChain N p)
    {D : SurplusTargets N p} {k : Tag} (hx : x∈forkOrdinary N p) (hy : y∈forkOrdinary N p)
    (h : valid D x k) (h' : valid D y k) : x=y := by
  rcases k with u|u
  · exact c.surplus_source_unique D u h.1 hx hy h.2.2 h'.2.2
  · exact G_injective (h.2.1.trans h'.2.1.symm)

end SurplusCover

open SurplusCover

/-- At surplus at most h, the ordinary primes outside a set of at most
2h+28 have distinct labels and satisfy the corresponding denominator bounds. -/
theorem FiveThirdsSupplierChain.surplus_cover {N p h : ℕ} (c : FiveThirdsSupplierChain N p)
    (hcap : (ordinarySplitSquares N p).card≤2*(N.factorization p+1).factorization 3+h) :
    ∃ S ⊆ forkOrdinary N p, S.card≤2*h+28 ∧ ∃ f : ℕ → Fin 6 × ℕ,
      Set.InjOn f (↑(forkOrdinary N p \ S) : Set ℕ) ∧
        ∀ x∈forkOrdinary N p \ S,surplusDenom (f x)≤x := by
  classical
  obtain ⟨D⟩ := c.exists_surplus_targets
  let X := forkOrdinary N p
  let T := ordinarySplitSquares N p
  let v := (N.factorization p+1).factorization 3
  let K := surplusKeys v
  let U := T \ K.image D.target
  have subChosen : K.image D.target⊆T := by
    intro r hr
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    exact D.mem u hu
  have smallU : U.card≤h := by
    dsimp only [U]
    rw [card_sdiff_of_subset subChosen,card_image_of_injOn D.injective,surplusKeys_card]
    change T.card≤2*v+h at hcap
    omega
  let A := X.filter fun x => ∃r∈U, r∣G x
  let B := X.filter fun x => ∃u∈K, u.2≤13 ∧ D.target u∣G x
  let C := X.filter fun x => G x=p ∨ G x=3*p
  have aSize : A.card≤2*U.card := c.square_sources_le_twice A U
    (filter_subset _ _) sdiff_subset (fun x hx => (mem_filter.mp hx).2)
  have bSize : B.card≤26 := by
    have witness (x : ℕ) (hx : x∈B) : ∃ u∈K, u.2≤13 ∧ D.target u∣G x := (mem_filter.mp hx).2
    choose! f fK small hits using witness
    have bound : B.card≤(surplusKeys 13).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        have pos := (mem_Icc.mp (mem_product.mp (fK x hx)).2).1
        exact mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨pos,small x hx⟩⟩
      · intro x hx y hy eq
        exact c.surplus_source_unique D (f x) (fK x hx) (mem_filter.mp hx).1 (mem_filter.mp hy).1
          (hits x hx) (eq ▸ hits y hy)
    simpa [surplusKeys_card] using bound
  have cSize : C.card≤2 := by
    have bound : C.card≤({p,3*p}:Finset ℕ).card := by
      apply card_le_card_of_injOn G _ G_injective.injOn
      intro x hx
      change G x∈({p,3*p}:Finset ℕ)
      simpa only [mem_insert,mem_singleton] using (mem_filter.mp hx).2
    exact bound.trans ((card_insert_le _ _).trans (by simp))
  let S := A∪B∪C
  have subS : S⊆X := union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have small : S.card≤2*h+28 := by
    have ab := card_union_le A B
    have abc := card_union_le (A∪B) C
    change (A∪B∪C).card≤2*h+28
    omega
  have classify (x : ℕ) (hm : x∈X \ S) : ∃ k : Tag, valid D x k := by
    obtain ⟨hx,out⟩ := mem_sdiff.mp hm
    have notA : x∉A := fun h => out (mem_union_left _ (mem_union_left _ h))
    have notB : x∉B := fun h => out (mem_union_left _ (mem_union_right _ h))
    have notC : x∉C := fun h => out (mem_union_right _ h)
    by_cases hit : ∃r∈T, r∣G x
    · obtain ⟨r,rt,dv⟩ := hit
      have selected : r∈K.image D.target := by
        by_contra no
        exact notA (mem_filter.mpr ⟨hx,r,mem_sdiff.mpr ⟨rt,no⟩,dv⟩)
      obtain ⟨u,hu,rfl⟩ := mem_image.mp selected
      have high : 14≤u.2 := by
        by_contra! lo
        exact notB (mem_filter.mpr ⟨hx,u,hu,by omega,dv⟩)
      exact ⟨.inl u,hu,high,dv⟩
    · obtain ⟨j,jpos,e,lower⟩ := c.pure_square_route hx hit
      have two : 2≤j := by
        by_contra! low
        have one : j=1 := by omega
        apply notC (mem_filter.mpr ⟨hx,?_⟩)
        simpa only [one,pow_one,G] using e
      rcases e with pure|three
      · exact ⟨.inr (false,j),two,by simpa [G] using pure,lower⟩
      · exact ⟨.inr (true,j),two,by simpa [G] using three,lower⟩
  choose! route good using classify
  refine ⟨S,subS,small,fun x => label (route x),?_,fun x hx => label_size c (good x hx)⟩
  intro x hx y hy eq
  have same := (label_recovers (good x hx)).symm.trans ((congrArg decode eq).trans (label_recovers (good y hy)))
  exact unique_source c (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 (good x hx) (same ▸ good y hy)

end OddPerfect.FiveThirds
