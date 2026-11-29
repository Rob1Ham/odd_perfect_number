module

public import OddPerfect.FiveThirdsSplitOrders
public import OddPerfect.FiveThirdsSurplusIndex
import all OddPerfect.FiveThirdsFixedRank
import all OddPerfect.PerfectSmoothSquareRank

/-!
# Ordinary square sources with no ordinary split recipient

BRANCH_MAP: ROOT. Closure argument: Exclude the whole family k−2v≤63 at
arbitrary v and E by bounding the ordinary abundancy from the sizes of its
forced recipients and pure powers.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

private theorem three_exponent_le_one (x : ℕ) : (x^2+x+1).factorization 3≤1 := by
  have check : ∀ a∈range 9, ¬9∣a^2+a+1 := by decide
  have hmod : x ≡ x%9 [MOD 9] := (Nat.mod_modEq _ _).symm
  have same := (((hmod.pow 2).add hmod).add (Nat.ModEq.refl 1)).dvd_iff dvd_rfl
  by_contra! large
  have dv := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity : x^2+x+1≠0)).mpr large
  exact check (x%9) (mem_range.mpr (Nat.mod_lt _ (by decide))) (same.mp dv)

/-- Without a split square recipient, the ordinary divisor sum is a supplier
power, possibly multiplied by one factor of three. Its exponent gives a
uniform lower bound on the ordinary base. -/
theorem FiveThirdsSupplierChain.pure_square_route {N p x : ℕ} (c : FiveThirdsSupplierChain N p)
    (hx : x∈forkOrdinary N p) (hn : ¬∃r∈ordinarySplitSquares N p,r∣x^2+x+1) :
    ∃ j : ℕ, 1≤j ∧ (x^2+x+1=p^j ∨ x^2+x+1=3*p^j) ∧ 100^j≤x := by
  let G := x^2+x+1
  obtain ⟨xp,_,_,_,_,xl,xs⟩ := ordinary_facts c hx
  have ps := c.supplier_gt_ten_thousand
  have cover : G.primeFactors⊆{3,p} := by
    intro r hr
    obtain ⟨rm,mod⟩ := OddPerfect.square_output_support c.perfect xp xs hr
    by_contra no
    simp only [mem_insert,mem_singleton,not_or] at no
    have res := mod.resolve_left no.1
    have split : r∈ordinarySplitSquares N p :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨rm,by simp [no.1,no.2,show r≠5 by omega]⟩,res⟩
    exact hn ⟨r,split,Nat.dvd_of_mem_primeFactors hr⟩
  have product : G=3^(G.factorization 3)*p^(G.factorization p) := calc
    G=∏r∈G.primeFactors,r^(G.factorization r) := Nat.prod_primeFactors_pow_factorization (by dsimp [G]; positivity)
    _=∏r∈({3,p}:Finset ℕ),r^(G.factorization r) := by
      apply prod_subset cover
      intro r _ absent
      have hz : G.factorization r=0 := Finsupp.notMem_support_iff.mp absent
      rw [hz,pow_zero]
    _=_ := by rw [prod_insert (by simp; omega),prod_singleton]
  let j := G.factorization p
  have small := three_exponent_le_one x
  have either : G=p^j ∨ G=3*p^j := by
    change G.factorization 3≤1 at small
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with h|h
    · exact Or.inl (by simpa only [h,pow_zero,one_mul,j] using product)
    · exact Or.inr (by simpa only [h,pow_one,j] using product)
  have pos : 1≤j := by
    by_contra! bad
    have j0 : j=0 := by omega
    rcases either with h|h <;> simp [G,j0] at h <;> omega
  have powBound : p^j≤G := either.elim (fun h => h.ge) (fun h => by rw [h]; omega)
  have from100 : (100^j)^2≤p^j := by
    rw [←pow_mul,Nat.mul_comm j 2,pow_mul]
    exact Nat.pow_le_pow_left (by omega : 10000≤p) _
  refine ⟨j,pos,either,?_⟩
  by_contra! lt
  have sq := Nat.pow_le_pow_left (show x+1≤100^j by omega) 2
  dsimp only [G] at powBound
  nlinarith

/-- The four order families above the initial thirteen levels. -/
@[expose] def surplusOrderLabel (b : Bool) (i : ℕ) : Fin 6 × ℕ :=
  (if b then (if i%2=0 then 2 else 3) else (if i%2=0 then 0 else 1),(i-14)/2)

private theorem twice_order_le {d r : ℕ} (odd : Odd d) (hr : r.Prime) (lo : 5<r)
    (ord : d∣r-1) : 2*d≤r-1 := by
  obtain ⟨a,ha⟩ := ord
  have ra := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have da := Nat.odd_iff.mp odd
  have az : 2≤a := by
    by_contra! bad
    have ab : a=0 ∨ a=1 := by omega
    rcases ab with h|h <;> simp [h] at ha <;> omega
  have bound := Nat.mul_le_mul_left d az
  omega

/-- Each order yields the corresponding exponential lower bound on the base
whose square divisor sum reaches its prime recipient. -/
theorem surplus_source_floor {b : Bool} {i r x : ℕ} (hi : 14 ≤ i)
    (hr : r.Prime) (hlo : 5<r) (hord : (if b then 5 else 1)*3^i∣r-1)
    (hdiv : r∣x^2+x+1) : surplusDenom (surplusOrderLabel b i)≤x := by
  have odd : Odd ((if b then 5 else 1)*3^i) :=
    (show Odd ((if b then 5 else 1) : ℕ) from by cases b <;> decide).mul ((by decide : Odd (3:ℕ)).pow)
  have lower := twice_order_le odd hr hlo hord
  have upper := Nat.le_of_dvd (by positivity : 0<x^2+x+1) hdiv
  let a := 3^(7+(i-14)/2)
  have pow : 3^i=a^2*3^(i%2) := by
    dsimp only [a]
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  have less {B : ℕ} (sq : B^2 ≤ 2*((if b then 5 else 1)*3^i)) : B≤x := by
    by_contra! bad
    have big := Nat.pow_le_pow_left (show x+1≤B by omega) 2
    have mid := ((sq.trans lower).trans (Nat.sub_le r 1)).trans upper
    have xpos : 0<x := by
      by_contra! z
      have zero : x=0 := by omega
      simp only [zero,zero_pow (by decide : 2≠0),add_zero,zero_add] at upper
      omega
    nlinarith only [big,mid,xpos]
  by_cases ev : i%2=0
  · cases b <;> apply less <;>
      simp [surplusOrderLabel,surplusDenom,ev,pow,a] <;> nlinarith
  · have rem : i%2=1 := by omega
    cases b <;> apply less <;>
      simp [surplusOrderLabel,surplusDenom,pow,rem,a] <;> nlinarith

end OddPerfect.FiveThirds
