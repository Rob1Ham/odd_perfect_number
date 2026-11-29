module

public import OddPerfect.FiveThirdsVariableSmall
import all OddPerfect.FiveThirdsSixtyOneFourLarge

/-!
# Small squares when only one higher prime can receive their outputs

BRANCH_MAP: ROOT. Rule out at most two additional high exponents in the
exact 5, 3², 13² case, for every exponent at 61.
-/

public section
namespace OddPerfect.FiveThirds.FiniteThreeHigh

/-- The previously separated square at 131 can send only to 17293. -/
@[expose] def sparseRows : List (ℕ × ℕ) := (17293,131)::rows

theorem sparse_small {x h : ℕ} (hh : h.Prime) (lb : 23≤h) (hp : x.Prime)
    (lo : 23≤x) (hi : x≤10000) (hm : x%3=2)
    (ht : ∀ p, p.Prime → p∣x^2+x+1 → p=13 ∨ p=61 ∨ p=h) :
    (h,x)∈sparseRows := by
  by_cases hx23 : x=23
  · subst x
    have forced := ht 7 (by decide) (by decide)
    omega
  have hx : 29≤x := by
    have odd := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  by_cases hx131 : x=131
  · subst x
    have forced := ht 17293 p17293 (by decide)
    have he : h=17293 := by omega
    simp [sparseRows,he]
  · apply List.mem_cons_of_mem
    apply small_mem_of_support hh hp hx hi hm hx131
    intro p pp hd
    rcases ht p pp hd with hv|hv|hv
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv))))

theorem sparse_unique {h x y : ℕ} (hx : (h,x)∈sparseRows) (hy : (h,y)∈sparseRows) : x=y := by
  have cert : ∀ z∈sparseRows, sparseRows.lookup z.1=some z.2 := by decide +kernel
  exact Option.some.inj ((cert _ hx).symm.trans (cert _ hy))

@[expose] def sparseLower (h x : ℕ) : ℚ :=
  componentAbundancy h 4 * componentAbundancy x 2

@[expose] def sparseUpper (h x : ℕ) : ℚ :=
  primeAbundancyLimit h * componentAbundancy x 2 * (1250/1247)

set_option maxRecDepth 20000 in
private theorem checked_core_gaps : ∀ z∈sparseRows,
    (2950753/2815321:ℚ)<sparseLower z.1 z.2 ∨ sparseUpper z.1 z.2≤(625/602:ℚ) := by
  decide +kernel

theorem sparse_core_gap {h x : ℕ} (mem : (h,x)∈sparseRows) :
    (2950753/2815321:ℚ)<componentAbundancy h 4 * componentAbundancy x 2 ∨
    primeAbundancyLimit h * componentAbundancy x 2 * (1250/1247)≤(625/602:ℚ) := by
  simpa only [sparseLower,sparseUpper,Prod.fst,Prod.snd] using checked_core_gaps (h,x) mem

theorem large_supplier_square_floor {p x : ℕ} (h : (p,x)∈sparseRows)
    (big : 78400≤p) (res : p%5=1) : 839≤x := by
  have cert : ∀ z∈sparseRows, 78400≤z.1 → z.1%5=1 → 839≤z.2 := by decide +kernel
  exact cert (p,x) h big res

end OddPerfect.FiveThirds.FiniteThreeHigh
