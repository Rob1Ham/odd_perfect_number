module

public import OddPerfect.FiveThirdsQuarticShape
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# Enumerating the smooth cofactors of the quartic block

BRANCH_MAP: ROOT (five-thirds).
Closure: Every cofactor in the quartic shape theorem appears in the list checked
against the integer interval for y. Partial products above the cap can be omitted
because every remaining factor is positive.
-/

public section

namespace OddPerfect.FiveThirds

private theorem chosen_product_mem (cap : ℕ) (f : ℕ → ℕ) (rows : List (ℕ × ℕ))
    {values : List ℕ} {n : ℕ} (hn : n ∈ values)
    (hb : ∀ r ∈ rows, 0 < r.1 ∧ f r.1 ≤ r.2)
    (hc : n*(rows.map (fun r => r.1^f r.1)).prod ≤ cap) :
    n*(rows.map (fun r => r.1^f r.1)).prod ∈ rows.foldl (extendQuarticProducts cap) values := by
  induction rows generalizing values n with
  | nil => simpa using hn
  | cons r rows ih =>
    obtain ⟨_,hbound⟩ := hb r (.head _)
    have htail (s) (hs : s ∈ rows) := hb s (.tail _ hs)
    have hp : 0 < (rows.map (fun s => s.1^f s.1)).prod := by
      apply List.prod_pos
      intro m hm
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
      exact pow_pos (htail s hs).1 _
    have hc' : n*r.1^f r.1*(rows.map (fun s => s.1^f s.1)).prod ≤ cap := by
      simpa [Nat.mul_assoc] using hc
    have hpart := (Nat.le_mul_of_pos_right (n*r.1^f r.1) hp).trans hc'
    have he : n*r.1^f r.1 ∈ extendQuarticProducts cap values r := by
      apply List.mem_flatMap.mpr
      refine ⟨n,hn,List.mem_filter.mpr ⟨?_,decide_eq_true hpart⟩⟩
      exact List.mem_map.mpr ⟨f r.1,List.mem_range.mpr (by omega),rfl⟩
    simpa [Nat.mul_assoc] using ih he htail hc'

/-- Completeness for the positive cofactors allowed by the quartic shape theorem.
No bound on the number of distinct prime factors of the cofactor is needed. -/
theorem mem_quarticProducts {u cap M : ℕ} (hu : 5794131 ≤ u) (hup : u.Prime)
    (hM : 0 < M) (hcap : M ≤ cap) (hmax : cap ≤ prefixQuartic 25000000000)
    (h61 : M.factorization 61 ≤ 3)
    (hs : ∀ q ∈ M.primeFactors, q ∈ ({61,131,251,5231,21491,u} : Finset ℕ) ∧ q%5=1) :
    M ∈ quarticProducts u cap := by
  let S : Finset ℕ := {61,131,251,5231,21491,u}
  let f := M.factorization
  have hprod : ∏ q ∈ S, q^f q = M := by
    calc
      _ = ∏ q ∈ M.primeFactors, q^f q := by
        symm
        apply Finset.prod_subset (fun q hq => (hs q hq).1)
        intro q _ hq
        have hz : f q = 0 := Finsupp.notMem_support_iff.mp hq
        simp [hz]
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  have hn61 : 61 ≠ u := by omega
  have hn131 : 131 ≠ u := by omega
  have hn251 : 251 ≠ u := by omega
  have hn5231 : 5231 ≠ u := by omega
  have hn21491 : 21491 ≠ u := by omega
  have hlist : ((quarticProductRows u).map (fun r => r.1^f r.1)).prod = M := by
    rw [← hprod]
    simp [quarticProductRows,S,hn61,hn131,hn251,hn5231,hn21491,Nat.mul_assoc]
  have hcop : u.Coprime quarticFixedBaseProduct := by
    have hc {a : ℕ} (ha : 0<a) (hau : a<u) : u.Coprime a :=
      hup.coprime_iff_not_dvd.mpr (fun hd => hau.not_ge (Nat.le_of_dvd ha hd))
    simp only [quarticFixedBaseProduct,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨hc (by decide) (by omega), hc (by decide) (by omega)⟩,
      hc (by decide) (by omega)⟩, hc (by decide) (by omega)⟩, hc (by decide) (by omega)⟩
  have hMu : f u ≤ (if u%5=1 ∧ 1<u ∧ u.Coprime quarticFixedBaseProduct then 7 else 0) := by
    by_cases hmod : u%5=1
    · rw [ite_eq_left (show u%5=1 ∧ 1<u ∧ u.Coprime quarticFixedBaseProduct from ⟨hmod,hup.one_lt,hcop⟩)]
      apply Nat.factorization_le_of_le_pow
      exact ((hcap.trans hmax).trans (by decide : prefixQuartic 25000000000 ≤ 5794131^7)).trans
        (Nat.pow_le_pow_left hu _)
    · simp only [hmod,false_and,ite_false,Nat.le_zero]
      apply Finsupp.notMem_support_iff.mp
      exact fun hm => hmod (hs u hm).2
  have hb : ∀ r ∈ quarticProductRows u, 0 < r.1 ∧ f r.1 ≤ r.2 := by
    intro r hr
    simp only [quarticProductRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,h61⟩
    · exact ⟨by decide,Nat.factorization_le_of_le_pow ((hcap.trans hmax).trans (by decide))⟩
    · exact ⟨by decide,Nat.factorization_le_of_le_pow ((hcap.trans hmax).trans (by decide))⟩
    · exact ⟨by decide,Nat.factorization_le_of_le_pow ((hcap.trans hmax).trans (by decide))⟩
    · exact ⟨by decide,Nat.factorization_le_of_le_pow ((hcap.trans hmax).trans (by decide))⟩
    · exact ⟨hup.pos,hMu⟩
  have hh := chosen_product_mem cap f (quarticProductRows u) (values:=[1]) (n:=1) (by simp) hb
    (by simpa [hlist] using hcap)
  simpa [quarticProducts,hlist] using hh

end OddPerfect.FiveThirds
