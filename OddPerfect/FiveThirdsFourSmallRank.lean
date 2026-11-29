module

public import OddPerfect.FiveThirdsFourSmallRankSound
public import OddPerfect.FiveThirdsFourSmallRankCertificates

/-!
# The product of the first four free cofactor primes

BRANCH_MAP: A1. Closure: reserving 61 and one prime above 10^32 leaves
six free bases on the eight-prime branch. Four of their opening labels
cost at most 59100838626068693 in the height bound.
-/

public section
namespace OddPerfect.FiveThirds.FourSmallRank

/-- The four smallest of six free bases have this bounded product. -/
theorem prod_take_four_le {xs : List ℕ} (e : ℕ → ℕ) (sorted : xs.Pairwise (· < ·))
    (good : ∀ p ∈ xs, p.Prime ∧ p%6=5 ∧ 4≤e p ∧ (e p%6=0 ∨ e p%6=4))
    (hlen : xs.length = 6)
    (lower : componentAbundancy 61 190 * (xs.map (fun p => componentAbundancy p (e p))).prod ≤ (65/61:ℚ))
    (upper : (65/61:ℚ) ≤ primeAbundancyLimit 61 * primeAbundancyLimit (10^32) *
      (xs.map (fun p => componentAbundancy p (e p))).prod) :
    (xs.take 4).prod ≤ 59100838626068693 :=
  of_checked e sorted good hlen lower upper six_checked

/-- A fifth free base in place of the last two gives a sharper product bound. -/
theorem prod_take_four_le_of_length_five {xs : List ℕ} (e : ℕ → ℕ) (sorted : xs.Pairwise (· < ·))
    (good : ∀ p ∈ xs, p.Prime ∧ p%6=5 ∧ 4≤e p ∧ (e p%6=0 ∨ e p%6=4))
    (hlen : xs.length = 5)
    (lower : componentAbundancy 61 190 * (xs.map (fun p => componentAbundancy p (e p))).prod ≤ (65/61:ℚ))
    (upper : (65/61:ℚ) ≤ primeAbundancyLimit 61 * primeAbundancyLimit (10^32) *
      (xs.map (fun p => componentAbundancy p (e p))).prod) :
    (xs.take 4).prod ≤ 39400559170775813 :=
  of_checked e sorted good hlen lower upper five_checked

end OddPerfect.FiveThirds.FourSmallRank
