module

public import OddPerfect.FiveThirdsResidualFloor

/-!
# Combining disjoint coprimality certificates

BRANCH_MAP: A1. Short arithmetic blocks bound the kernel cost of verifying
the longest progressions. Each combination uses coprimality of a product.
-/

public section
namespace OddPerfect.FiveThirds.ResidualFloor

theorem block_join {R d a t : ℕ} (left : R.Coprime (blockProduct d a t))
    (right : R.Coprime (blockProduct d (a+d*2^t) t)) :
    R.Coprime (blockProduct d a (t+1)) := left.mul_right right

theorem initial_short {R d a t n : ℕ} (short : n < 2^t)
    (checked : R.Coprime (initialTerms d a t n)) : R.Coprime (initialTerms d a (t+1) n) := by
  simpa only [initialTerms, ite_eq_left short] using checked

theorem initial_join {R d a t n : ℕ} (long : ¬ n < 2^t)
    (left : R.Coprime (blockProduct d a t))
    (right : R.Coprime (initialTerms d (a+d*2^t) t (n-2^t))) :
    R.Coprime (initialTerms d a (t+1) n) := by
  simpa only [initialTerms, ite_eq_right long] using left.mul_right right

theorem floorCheck_of_blocks {n a b bound depth d start count : ℕ}
    (difference : d = 2*n) (first : start = d+1) (terms : count = (bound-1)/d)
    (width : count ≤ 2^depth)
    (checked : (residual n a b).Coprime (initialTerms d start depth count)) :
    floorCheck n a b bound depth = true := by
  subst start count d
  exact decide_eq_true ⟨width, checked⟩

end OddPerfect.FiveThirds.ResidualFloor
