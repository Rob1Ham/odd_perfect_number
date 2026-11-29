module

public import OddPerfect.FiveThirdsForkClosure
public import OddPerfect.SteuerwaldFree
import OddPerfect.Valuations
import all OddPerfect.FiveThirdsResidualRank

/-!
# Counting ordinary square components at a fixed exponent of three

BRANCH_MAP: ROOT. Closure argument: bound every actual two-high candidate of
fixed E by a computable function of E, allowing unrestricted p,F and square support.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

@[expose] def ordinarySplitSquares (N p : ℕ) : Finset ℕ :=
  (forkOrdinary N p).filter fun r => r%3=1

private theorem ordinary_facts {N p x : ℕ} (c : FiveThirdsSupplierChain N p)
    (hm : x∈forkOrdinary N p) :
    x.Prime ∧ x∣N ∧ x≠3 ∧ x≠5 ∧ x≠p ∧ 5<x ∧ N.factorization x=2 := by
  obtain ⟨mem,exc⟩ := mem_sdiff.mp hm
  simp only [mem_insert,mem_singleton,not_or] at exc
  have pr := Nat.prime_of_mem_primeFactors mem
  have dv := Nat.dvd_of_mem_primeFactors mem
  exact ⟨pr,dv,exc.1,exc.2.1,exc.2.2,by have := c.ordinary_above_thousand x hm; omega,
    c.square dv pr exc.1 exc.2.1 exc.2.2⟩

/-- In addition to the component at five, each ordinary split square consumes
a factor of three from the perfect-number balance. -/
theorem FiveThirdsSupplierChain.split_square_count {N p : ℕ} (c : FiveThirdsSupplierChain N p) :
    (ordinarySplitSquares N p).card+1≤N.factorization 3 := by
  let T := ordinarySplitSquares N p
  have not5 : 5∉T := fun hm => (by decide : ¬5%3=1) (mem_filter.mp hm).2
  have m5 : 5∈N.primeFactors := Finsupp.mem_support_iff.mpr (by
    change N.factorization 5≠0
    rw [c.five]; decide)
  have bound := card_le_factorization_of_sigma_sources c.perfect (by decide : Odd 3) Nat.prime_three
    (insert 5 T) (insert_subset m5 (fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).1)) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · rw [c.five,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
        decide
      · obtain ⟨m,mod⟩ := mem_filter.mp h
        obtain ⟨prime,_,_,_,_,_,sq⟩ := ordinary_facts c m
        rw [sq]
        exact ((sigma_modEq_of_one prime (show x≡1 [MOD 3] from mod) 2).dvd_iff dvd_rfl).mpr dvd_rfl)
  rwa [card_insert_of_notMem not5] at bound

private theorem inert_of_ordinary_nonsplit {N p x : ℕ} (c : FiveThirdsSupplierChain N p)
    (hm : x∈forkOrdinary N p) (hn : x%3≠1) : x%3=2 := by
  obtain ⟨hp,_,nx,_,_,_,_⟩ := ordinary_facts c hm
  have nd : ¬3∣x := fun h => nx ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  omega

private theorem nonsupplier_output {N p x r : ℕ} (c : FiveThirdsSupplierChain N p)
    (hx : x∈forkOrdinary N p) (xm : x%3=2) (hr : r∈(x^2+x+1).primeFactors)
    (ne : r≠p) : r∈ordinarySplitSquares N p := by
  have qp := Nat.prime_of_mem_primeFactors hr
  have dv := Nat.dvd_of_mem_primeFactors hr
  have mod := (show x≡2 [MOD 3] from xm)
  have gm : x^2+x+1≡1 [MOD 3] := (((mod.pow 2).add mod).add (Nat.ModEq.refl 1)).trans (by decide)
  have n3 : r≠3 := by
    rintro rfl
    exact (by decide : ¬3∣1) ((gm.dvd_iff dvd_rfl).mp dv)
  have rm := (prime_dvd_sq_add_self_add_one qp dv).resolve_left n3
  have lt7 : 7≤r := by
    have odd := qp.eq_two_or_odd
    have := qp.one_lt
    rcases odd with eq|odd
    · omega
    · omega
  obtain ⟨xp,xd,x3,x5,xp',_,_⟩ := ordinary_facts c hx
  have rd := c.step x xd xp x3 x5 xp' r qp lt7 dv
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,rd,c.perfect.2.ne'⟩,
    by simp [n3,show r≠5 by omega,ne]⟩,rm⟩

private theorem eq_supplier_power {N p x : ℕ} (c : FiveThirdsSupplierChain N p)
    (hx : x∈forkOrdinary N p) (xm : x%3=2)
    (no : ¬∃ r∈ordinarySplitSquares N p,r∣x^2+x+1) :
    x^2+x+1=p^(x^2+x+1).factorization p := by
  let G := x^2+x+1
  have all (r : ℕ) (hr : r∈G.primeFactors) : r=p := by
    by_contra ne
    exact no ⟨r,nonsupplier_output c hx xm hr ne,Nat.dvd_of_mem_primeFactors hr⟩
  have prod := Nat.prod_primeFactors_pow_factorization (by dsimp [G]; positivity : G≠0)
  exact prod.trans (prod_eq_single p (fun b hb ne => (ne (all b hb)).elim) (fun h => by
    have hz : G.factorization p=0 := Finsupp.notMem_support_iff.mp h
    rw [hz,pow_zero]))

private theorem squares_hit_at_most_twice {N p : ℕ} (c : FiveThirdsSupplierChain N p)
    (S : Finset ℕ) (sub : S⊆forkOrdinary N p)
    (has : ∀ x∈S,∃ r∈ordinarySplitSquares N p,r∣x^2+x+1) :
    S.card≤2*(ordinarySplitSquares N p).card := by
  classical
  choose! target mem dv using has
  apply card_le_mul_card_image_of_maps_to mem
  intro r hr
  let U := S.filter fun x => target x=r
  obtain ⟨prime,_,_,_,_,lo,sq⟩ := ordinary_facts c (mem_filter.mp hr).1
  have bound := card_le_factorization_of_sigma_sources c.perfect (prime.odd_of_ne_two (by omega)) prime
    U (fun x hx => (mem_sdiff.mp (sub (mem_filter.mp hx).1)).1) (by
      intro x hx
      obtain ⟨m,eq⟩ := mem_filter.mp hx
      obtain ⟨xp,_,_,_,_,_,xs⟩ := ordinary_facts c (sub m)
      rw [xs,sigma_one_apply_prime_pow xp]
      subst r
      simpa [sum_range_succ,add_comm,add_assoc,add_left_comm] using dv x m)
  rwa [sq] at bound

/-- The ordinary inert squares either use the two copies available at an
ordinary split target, or have a pure supplier power as their output. Each
admissible exponent identifies at most one base in the latter case. -/
theorem FiveThirdsSupplierChain.rank_of_pure_square_bound {N p : ℕ} (c : FiveThirdsSupplierChain N p)
    (pure : ∀ x j : ℕ, x.Prime → 5<x → x%3=2 → x∣N → x^2+x+1=p^j →
      1≤j ∧ j≤N.factorization 3/4) :
    N.primeFactors.card≤3*N.factorization 3+N.factorization 3/4 := by
  classical
  let D := forkOrdinary N p
  let T := ordinarySplitSquares N p
  let U := D.filter fun x => ¬x%3=1
  let hits (x : ℕ) := ∃ r∈T,r∣x^2+x+1
  let V := U.filter hits
  let W := U.filter fun x => ¬hits x
  have first : T.card+U.card=D.card := card_filter_add_card_filter_not _
  have second : V.card+W.card=U.card := card_filter_add_card_filter_not _
  have mixed : V.card≤2*T.card := squares_hit_at_most_twice c V
    (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1) (fun x hx => (mem_filter.mp hx).2)
  let j (x : ℕ) := (x^2+x+1).factorization p
  have pure_data (x : ℕ) (hx : x∈W) : x^2+x+1=p^(j x) ∧ 1≤j x ∧ j x≤N.factorization 3/4 := by
    obtain ⟨u,hn⟩ := mem_filter.mp hx
    obtain ⟨m,ns⟩ := mem_filter.mp u
    have xm := inert_of_ordinary_nonsplit c m ns
    obtain ⟨prime,div,_,_,_,lo,_⟩ := ordinary_facts c m
    have pow := eq_supplier_power c m xm hn
    exact ⟨pow,pure x (j x) prime lo xm div pow⟩
  have pure_count : W.card≤(Icc 1 (N.factorization 3/4)).card := by
    apply card_le_card_of_injOn j (fun x hx => mem_Icc.mpr (pure_data x hx).2)
    intro x mx y my eq
    have g := (pure_data x mx).1.trans ((congrArg (p^·) eq).trans (pure_data y my).1.symm)
    rcases lt_trichotomy x y with lt|same|lt
    · have := Nat.pow_le_pow_left lt.le 2; omega
    · exact same
    · have := Nat.pow_le_pow_left lt.le 2; omega
  rw [Nat.card_Icc] at pure_count
  have head : ({3,5,p}:Finset ℕ).card=3 := by
    have := c.supplier_gt_ten_thousand
    simp [show 3≠p by omega,show 5≠p by omega]
  have size : D.card=N.primeFactors.card-3 := by
    change (N.primeFactors \ {3,5,p}).card=_
    rw [card_sdiff_of_subset (head_subset c),head]
  have bound : T.card+1≤N.factorization 3 := c.split_square_count
  omega

end OddPerfect.FiveThirds
