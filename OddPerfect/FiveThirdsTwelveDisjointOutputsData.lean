module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Finite component factors for three selected bases

BRANCH_MAP: A1. Every prime index through 101 either gives a small
forbidden divisor or leaves a residual coprime to the other two sources.
-/
public section
namespace OddPerfect.FiveThirds.TwelveDisjoint
open Finset

@[expose] def fixed : Finset ℕ := {61,41,47,2063,3329}
@[expose] def fixedProduct : ℕ := 61*41*47*2063*3329
@[expose] def geom (p n : ℕ) : ℕ := ∑ i ∈ range n, p^i
@[expose] def residual (p n : ℕ) := geom p n / (if p=3329 ∧ n=13 then 13 else 1)

@[expose] def good : ℕ → List ℕ
  | 47 => [29, 71, 79, 97]
  | 2063 => [17, 31, 41, 47, 61, 71, 79]
  | 3329 => [13, 17, 19, 31, 43, 83, 97]
  | _ => []

@[expose] def bad : ℕ → List (ℕ × ℕ)
  | 47 => [(2, 2), (3, 37), (5, 11), (7, 43), (11, 134707), (13, 53), (17, 3571), (19, 419), (23, 23), (31, 311), (37, 149333), (41, 122099), (43, 173), (47, 1693), (53, 107), (59, 4603), (61, 367), (67, 269), (73, 11681), (83, 167), (89, 179), (101, 607)]
  | 2063 => [(2, 2), (3, 19), (5, 11701), (7, 4229), (11, 23), (13, 53), (19, 191), (23, 33857), (29, 59), (37, 223), (43, 173), (53, 107), (59, 709), (67, 269), (73, 1753), (83, 499), (89, 1069), (97, 434561), (101, 607)]
  | 3329 => [(2, 2), (3, 7), (5, 1171), (7, 29), (11, 208759), (23, 47657), (29, 59), (37, 2591), (41, 83), (47, 283), (53, 107), (59, 32569), (61, 8419), (67, 223781), (71, 10651), (73, 439), (79, 4583), (89, 179), (101, 9293)]
  | _ => []

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem cover {p n : ℕ} (base : p ∈ [47,2063,3329]) (prime : n.Prime) (cap : n ≤ 101) :
    n ∈ good p ∨ n ∈ (bad p).map Prod.fst := by
  have chk : [47,2063,3329].all (fun p => (List.range 102).all (fun n => decide
      (n.Prime → n ∈ good p ∨ n ∈ (bad p).map Prod.fst))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp chk p base) n
    (List.mem_range.mpr (by omega))) prime

theorem bad_arithmetic {p n q : ℕ} (base : p ∈ [47,2063,3329]) (row : (n,q) ∈ bad p) :
    1 < q ∧ q ≤ 10^6 ∧ q.Coprime (65*fixedProduct) ∧ q ∣ geom p n := by
  have chk : [47,2063,3329].all (fun p => (bad p).all (fun r => decide
      (1 < r.2 ∧ r.2 ≤ 10^6 ∧ r.2.Coprime (65*fixedProduct) ∧ r.2 ∣ geom p r.1))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp chk p base) _ row)

theorem good_arithmetic {p n : ℕ} (base : p ∈ [47,2063,3329]) (row : n ∈ good p) :
    1 < residual p n ∧ (residual p n).Coprime (65*fixedProduct) ∧
      residual p n ∣ geom p n ∧ residual p n % 3 = 1 ∧
      (residual p n).sqrt * (residual p n).sqrt ≠ residual p n := by
  have chk : [47,2063,3329].all (fun p => (good p).all (fun n =>
      let r := residual p n
      decide (1 < r ∧ r.Coprime (65*fixedProduct) ∧ r ∣ geom p n ∧ r%3=1 ∧ r.sqrt*r.sqrt≠r))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp chk p base) n row)

theorem pair_coprime {a b m n : ℕ} (bases : (a,b) ∈ [(47,2063),(47,3329),(2063,3329)])
    (ma : m ∈ good a) (nb : n ∈ good b) : (residual a m).Coprime (residual b n) := by
  have chk : [(47,2063),(47,3329),(2063,3329)].all (fun pair =>
      (good pair.1).all (fun m => (good pair.2).all (fun n =>
        decide ((residual pair.1 m).Coprime (residual pair.2 n)))) ) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp chk (a,b) bases) m ma) n nb)

end OddPerfect.FiveThirds.TwelveDisjoint
