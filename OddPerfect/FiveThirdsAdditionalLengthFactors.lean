module

public import OddPerfect.FiveThirdsPublishedLengthFactors
import Mathlib.Tactic.Primality

/-!
# Further prime divisors of the length-n geometric sums at 61

BRANCH_MAP: A1. For every listed length, a verified prime one modulo three
must occur in the cofactor. This excludes every multiple of that length
at 61 in the two-residue branch, at arbitrary support size.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Mathlib.Tactic.Primality

/-- One forbidden prime per length. -/
@[expose] def additionalFactorRows : List (ℕ × ℕ) := [
  (1217, 16504024213),
  (1637, 43182413179),
  (1901, 5440046077),
  (1949, 56712719233),
  (2063, 30229105993),
  (2267, 2375453281),
  (3251, 13355036479),
  (3557, 17021589547),
  (4229, 1680317029),
  (4643, 222587787931),
  (5153, 7277633431),
  (6011, 1369353889),
  (6197, 3330391741),
  (6659, 9173438401),
  (6869, 12623188777),
  (6959, 4815154789),
  (7433, 38003828917),
  (7877, 3682891351),
  (8447, 6390239971),
  (8513, 31824352213),
  (8699, 1382827837),
  (9767, 1785602941),
  (10211, 1735053121),
  (10607, 4724654797)]

private theorem primeAt1217 : Nat.Prime 16504024213 := by primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 3, 13, 743, 1217] },
    .lucas { root := 3, primeFactors := [2, 19] }])

private theorem primeAt1637 : Nat.Prime 43182413179 := by primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 257, 1637, 17107] },
    .lucas { root := 2, primeFactors := [2, 409] },
    .lucas { root := 3, primeFactors := [2, 3, 2851] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 19] }])

private theorem primeAt1901 : Nat.Prime 5440046077 := by primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 1901, 26497] },
    .lucas { root := 2, primeFactors := [2, 5, 19] },
    .lucas { root := 5, primeFactors := [2, 3, 23] }])

private theorem primeAt1949 : Nat.Prime 56712719233 := by primality (cert := .witnesses [
    .lucas { root := 10, primeFactors := [2, 3, 13, 29, 67, 1949] },
    .lucas { root := 2, primeFactors := [2, 487] }])

private theorem primeAt2063 : Nat.Prime 30229105993 := by primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 2063, 610541] },
    .lucas { root := 5, primeFactors := [2, 1031] },
    .lucas { root := 14, primeFactors := [2, 5, 103] },
    .lucas { root := 3, primeFactors := [2, 5, 7, 89] }])

private theorem primeAt2267 : Nat.Prime 2375453281 := by primality (cert := .witnesses [
    .lucas { root := 13, primeFactors := [2, 3, 5, 37, 59, 2267] },
    .lucas { root := 2, primeFactors := [2, 11, 103] }])

private theorem primeAt3251 : Nat.Prime 13355036479 := by primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 7, 3251, 32603] },
    .lucas { root := 6, primeFactors := [2, 5, 13] },
    .lucas { root := 2, primeFactors := [2, 16301] },
    .lucas { root := 2, primeFactors := [2, 5, 163] }])

private theorem primeAt3557 : Nat.Prime 17021589547 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 13, 19, 3229, 3557] },
    .lucas { root := 6, primeFactors := [2, 3, 269] },
    .lucas { root := 2, primeFactors := [2, 7, 127] }])

private theorem primeAt4229 : Nat.Prime 1680317029 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 13, 283, 4229] },
    .lucas { root := 2, primeFactors := [2, 7, 151] }])

private theorem primeAt4643 : Nat.Prime 222587787931 := by primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 5, 17, 23, 61, 67, 4643] },
    .lucas { root := 5, primeFactors := [2, 11, 211] }])

private theorem primeAt5153 : Nat.Prime 7277633431 := by primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 3, 5, 179, 263, 5153] },
    .lucas { root := 5, primeFactors := [2, 7, 23] }])

private theorem primeAt6011 : Nat.Prime 1369353889 := by primality (cert := .witnesses [
    .lucas { root := 22, primeFactors := [2, 3, 7, 113, 6011] },
    .lucas { root := 2, primeFactors := [2, 5, 601] }])

private theorem primeAt6197 : Nat.Prime 3330391741 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 5, 13, 53, 6197] },
    .lucas { root := 2, primeFactors := [2, 1549] },
    .lucas { root := 2, primeFactors := [2, 3, 43] }])

private theorem primeAt6659 : Nat.Prime 9173438401 := by primality (cert := .witnesses [
    .lucas { root := 17, primeFactors := [2, 3, 5, 7, 41, 6659] },
    .lucas { root := 2, primeFactors := [2, 3329] },
    .lucas { root := 3, primeFactors := [2, 13] }])

private theorem primeAt6869 : Nat.Prime 12623188777 := by primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 11, 6869, 6961] },
    .lucas { root := 2, primeFactors := [2, 17, 101] },
    .lucas { root := 13, primeFactors := [2, 3, 5, 29] }])

private theorem primeAt6959 : Nat.Prime 4815154789 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 23, 109, 6959] },
    .lucas { root := 7, primeFactors := [2, 7, 71] }])

private theorem primeAt7433 : Nat.Prime 38003828917 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 17, 71, 353, 7433] },
    .lucas { root := 3, primeFactors := [2, 929] }])

private theorem primeAt7877 : Nat.Prime 3682891351 := by primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 3, 5, 1039, 7877] },
    .lucas { root := 3, primeFactors := [2, 3, 173] },
    .lucas { root := 2, primeFactors := [2, 11, 179] }])

private theorem primeAt8447 : Nat.Prime 6390239971 := by primality (cert := .witnesses [
    .lucas { root := 10, primeFactors := [2, 3, 5, 151, 167, 8447] },
    .lucas { root := 5, primeFactors := [2, 41, 103] }])

private theorem primeAt8513 : Nat.Prime 31824352213 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 61, 5107, 8513] },
    .lucas { root := 2, primeFactors := [2, 3, 23, 37] },
    .lucas { root := 5, primeFactors := [2, 7, 19] }])

private theorem primeAt8699 : Nat.Prime 1382827837 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 13, 1019, 8699] },
    .lucas { root := 2, primeFactors := [2, 4349] },
    .lucas { root := 2, primeFactors := [2, 1087] },
    .lucas { root := 3, primeFactors := [2, 3, 181] }])

private theorem primeAt9767 : Nat.Prime 1785602941 := by primality (cert := .witnesses [
    .lucas { root := 13, primeFactors := [2, 3, 5, 11, 277, 9767] },
    .lucas { root := 5, primeFactors := [2, 19, 257] }])

private theorem primeAt10211 : Nat.Prime 1735053121 := by primality (cert := .witnesses [
    .lucas { root := 22, primeFactors := [2, 3, 5, 59, 10211] },
    .lucas { root := 6, primeFactors := [2, 5, 1021] }])

private theorem primeAt10607 : Nat.Prime 4724654797 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 10607, 12373] },
    .lucas { root := 5, primeFactors := [2, 5303] },
    .lucas { root := 5, primeFactors := [2, 11, 241] },
    .lucas { root := 2, primeFactors := [2, 3, 1031] },
    .lucas { root := 14, primeFactors := [2, 5, 103] }])

private theorem row_prime {r : ℕ × ℕ} (mem : r ∈ additionalFactorRows) : r.2.Prime := by
  simp only [additionalFactorRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact primeAt1217
  · exact primeAt1637
  · exact primeAt1901
  · exact primeAt1949
  · exact primeAt2063
  · exact primeAt2267
  · exact primeAt3251
  · exact primeAt3557
  · exact primeAt4229
  · exact primeAt4643
  · exact primeAt5153
  · exact primeAt6011
  · exact primeAt6197
  · exact primeAt6659
  · exact primeAt6869
  · exact primeAt6959
  · exact primeAt7433
  · exact primeAt7877
  · exact primeAt8447
  · exact primeAt8513
  · exact primeAt8699
  · exact primeAt9767
  · exact primeAt10211
  · exact primeAt10607

private theorem row_checks : ∀ r ∈ additionalFactorRows,
    0 < r.1 ∧ 65 < r.2 ∧ r.2%3 = 1 ∧ powMod 61 r.1 r.2 = 1 := by decide +kernel

/-- An exclusion at every support size for each listed length at 61. -/
theorem five_thirds_additional_factor_excluded {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    {r : ℕ × ℕ} (row : r ∈ additionalFactorRows) : ¬r.1 ∣ d.factorization 61+1 := by
  obtain ⟨v,_,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  obtain ⟨pos,big,res,power⟩ := row_checks r row
  rw [same]
  intro len
  have mem := cofactor_prime_of_sixty_one_power hv bal pos (row_prime row) big power len
  have eq := hs _ mem res
  omega

end OddPerfect.FiveThirds
