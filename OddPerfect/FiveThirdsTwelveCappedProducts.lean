module

public import OddPerfect.FiveThirdsTwelveCappedRows
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Products of the surviving component factors

BRANCH_MAP: A1. A prime dividing a residual divides the product for its
base. A balanced multiplication tree keeps the exact products practical
for the kernel, and has the same value as the ordinary list product.
-/

public section
namespace OddPerfect.FiveThirds.TwelveCapped

@[expose] def balancedProduct (f : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | 0, ns => (ns.map f).prod
  | depth + 1, ns =>
    let middle := ns.length / 2
    balancedProduct f depth (ns.take middle) * balancedProduct f depth (ns.drop middle)

private theorem balanced_eq_prod (f : ℕ → ℕ) (depth : ℕ) (ns : List ℕ) :
    balancedProduct f depth ns = (ns.map f).prod := by
  induction depth generalizing ns with
  | zero => rfl
  | succ depth ih =>
    rw [balancedProduct, ih, ih, ← List.prod_append, ← List.map_append, List.take_append_drop]

@[expose] def rowProduct (p : ℕ) : ℕ := balancedProduct (residual p) 9 (rows p)

theorem residual_dvd_rowProduct {p n : ℕ} (hn : n ∈ rows p) :
    residual p n ∣ rowProduct p := by
  unfold rowProduct
  rw [balanced_eq_prod]
  exact List.dvd_prod (List.mem_map.mpr ⟨n, hn, rfl⟩)

end OddPerfect.FiveThirds.TwelveCapped
