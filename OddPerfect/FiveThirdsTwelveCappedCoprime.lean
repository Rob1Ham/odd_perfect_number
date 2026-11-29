module

public import OddPerfect.FiveThirdsTwelveCappedProducts

/-!
# Coprimality between the three full lists of component factors

BRANCH_MAP: A1. The first gcd separates 47 from 2063. The second
separates 3329 from both. Each gcd is reduced by Lean's kernel.
-/

public section
namespace OddPerfect.FiveThirds.TwelveCapped

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

private theorem first_pair : (rowProduct 47).Coprime (rowProduct 2063) := by decide +kernel

private theorem third_against_both : (rowProduct 47 * rowProduct 2063).Coprime (rowProduct 3329) := by
  decide +kernel

theorem pair_coprime {a b m n : ℕ} (bases : (a,b) ∈ [(47,2063),(47,3329),(2063,3329)])
    (ma : m ∈ rows a) (nb : n ∈ rows b) : (residual a m).Coprime (residual b n) := by
  apply Nat.Coprime.of_dvd (residual_dvd_rowProduct ma) (residual_dvd_rowProduct nb)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at bases
  rcases bases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact first_pair
  · exact third_against_both.of_dvd_left (dvd_mul_right _ _)
  · exact third_against_both.of_dvd_left (dvd_mul_left _ _)

end OddPerfect.FiveThirds.TwelveCapped
