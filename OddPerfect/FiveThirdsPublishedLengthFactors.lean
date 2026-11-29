module

public import OddPerfect.FiveThirdsRankCandidates
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime

/-!
# Additional base-61 factors in Ochem and Rao's public table

BRANCH_MAP: A1. At the sixteen listed lengths a published divisor of the
geometric sum is a prime one modulo three. The two-residue branch therefore
excludes every multiple of these lengths, independently of the support size.
Source: https://www.lirmm.fr/~ochem/opn/checkfacts.txt (base 61).
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Mathlib.Tactic.Primality

/-- One published forbidden prime output per length in the 417-entry list. -/
@[expose] def ochemLengthRows : List (ℕ × ℕ) := [(431, 2191451797417),
  (479, 3403979323351),
  (491, 480410644844851065017938403317561),
  (503, 192319459540285890410677),
  (521, 1063355791),
  (563, 11832461779),
  (599, 6060077674891),
  (617, 6001144271786233),
  (701, 19375847497),
  (743, 891654859323271),
  (761, 943527134569),
  (839, 460548523027),
  (863, 18671476494992821),
  (881, 912017270715511),
  (983, 19328377087),
  (1103, 106615860877)]

private theorem primeAt431 : Nat.Prime 2191451797417 := by primality (cert := .witnesses [
    .lucas { root := 10, primeFactors := [2, 3, 7, 149, 229, 431, 887] }])

private theorem primeAt479 : Nat.Prime 3403979323351 := by primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 5, 479, 47376191] },
    .lucas { root := 7, primeFactors := [2, 5, 4737619] },
    .lucas { root := 2, primeFactors := [2, 3, 263201] },
    .lucas { root := 3, primeFactors := [2, 5, 7, 47] }])

private theorem primeAt491 : Nat.Prime 480410644844851065017938403317561 := by primality (cert := .witnesses [
    .lucas { root := 11, primeFactors := [2, 3, 5, 157, 491, 2297, 8699, 1146634493, 2266704481] },
    .lucas { root := 5, primeFactors := [2, 7, 41] },
    .lucas { root := 2, primeFactors := [2, 4349] },
    .lucas { root := 2, primeFactors := [2, 1087] },
    .lucas { root := 3, primeFactors := [2, 3, 181] },
    .lucas { root := 2, primeFactors := [2, 16189, 17707] },
    .lucas { root := 2, primeFactors := [2, 3, 19, 71] },
    .lucas { root := 3, primeFactors := [2, 3, 13, 227] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 59, 80039] },
    .lucas { root := 11, primeFactors := [2, 7, 5717] },
    .lucas { root := 2, primeFactors := [2, 1429] },
    .lucas { root := 6, primeFactors := [2, 3, 7, 17] }])

private theorem primeAt503 : Nat.Prime 192319459540285890410677 := by primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 13, 503, 816976175172409519] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 1439, 1372243, 9850727] },
    .lucas { root := 7, primeFactors := [2, 719] },
    .lucas { root := 2, primeFactors := [2, 3, 228707] },
    .lucas { root := 2, primeFactors := [2, 173, 661] },
    .lucas { root := 5, primeFactors := [2, 4925363] },
    .lucas { root := 2, primeFactors := [2, 13, 189437] },
    .lucas { root := 2, primeFactors := [2, 13, 3643] },
    .lucas { root := 2, primeFactors := [2, 3, 607] }])

private theorem primeAt521 : Nat.Prime 1063355791 := by primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 521, 9719] },
    .lucas { root := 17, primeFactors := [2, 43, 113] }])

private theorem primeAt563 : Nat.Prime 11832461779 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 443, 563, 7907] },
    .lucas { root := 2, primeFactors := [2, 59, 67] }])

private theorem primeAt599 : Nat.Prime 6060077674891 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 5, 47, 599, 2203, 3257] },
    .lucas { root := 5, primeFactors := [2, 3, 367] },
    .lucas { root := 3, primeFactors := [2, 11, 37] }])

private theorem primeAt617 : Nat.Prime 6001144271786233 := by primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 353, 617, 382685231] },
    .lucas { root := 11, primeFactors := [2, 5, 38268523] },
    .lucas { root := 2, primeFactors := [2, 3, 2126029] },
    .lucas { root := 6, primeFactors := [2, 3, 23, 7703] },
    .lucas { root := 5, primeFactors := [2, 3851] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 11] }])

private theorem primeAt701 : Nat.Prime 19375847497 := by primality (cert := .witnesses [
    .lucas { root := 10, primeFactors := [2, 3, 23, 701, 16691] },
    .lucas { root := 6, primeFactors := [2, 5, 1669] },
    .lucas { root := 2, primeFactors := [2, 3, 139] }])

private theorem primeAt743 : Nat.Prime 891654859323271 := by primality (cert := .witnesses [
    .lucas { root := 12, primeFactors := [2, 3, 5, 7, 31, 37, 743, 553583] },
    .lucas { root := 5, primeFactors := [2, 41, 43, 157] }])

private theorem primeAt761 : Nat.Prime 943527134569 := by primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 19, 761, 2718973] },
    .lucas { root := 2, primeFactors := [2, 3, 75527] },
    .lucas { root := 5, primeFactors := [2, 11, 3433] },
    .lucas { root := 5, primeFactors := [2, 3, 11, 13] }])

private theorem primeAt839 : Nat.Prime 460548523027 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 839, 30495863] },
    .lucas { root := 5, primeFactors := [2, 15247931] },
    .lucas { root := 2, primeFactors := [2, 5, 83, 18371] },
    .lucas { root := 11, primeFactors := [2, 5, 11, 167] }])

private theorem primeAt863 : Nat.Prime 18671476494992821 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 5, 73, 101, 463, 863, 1447] },
    .lucas { root := 3, primeFactors := [2, 3, 241] }])

private theorem primeAt881 : Nat.Prime 912017270715511 := by primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 5, 881, 2689, 3217, 3989] },
    .lucas { root := 19, primeFactors := [2, 3, 7] },
    .lucas { root := 5, primeFactors := [2, 3, 67] },
    .lucas { root := 2, primeFactors := [2, 997] }])

private theorem primeAt983 : Nat.Prime 19328377087 := by primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 17, 983, 21419] },
    .lucas { root := 2, primeFactors := [2, 10709] },
    .lucas { root := 2, primeFactors := [2, 2677] },
    .lucas { root := 2, primeFactors := [2, 3, 223] }])

private theorem primeAt1103 : Nat.Prime 106615860877 := by primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 7, 17, 23, 109, 1103] },
    .lucas { root := 5, primeFactors := [2, 19, 29] }])

private theorem row_prime {r : ℕ × ℕ} (mem : r ∈ ochemLengthRows) : Nat.Prime r.2 := by
  simp only [ochemLengthRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact primeAt431
  · exact primeAt479
  · exact primeAt491
  · exact primeAt503
  · exact primeAt521
  · exact primeAt563
  · exact primeAt599
  · exact primeAt617
  · exact primeAt701
  · exact primeAt743
  · exact primeAt761
  · exact primeAt839
  · exact primeAt863
  · exact primeAt881
  · exact primeAt983
  · exact primeAt1103

private theorem row_data : ∀ r ∈ ochemLengthRows,
    0 < r.1 ∧ 65 < r.2 ∧ r.2 % 3 = 1 ∧ powMod 61 r.1 r.2 = 1 := by decide +kernel

/-- A positive length n with a prime q above 65 and 61^n = 1 modulo q
forces q at every multiple of n in the cofactor length. -/
theorem cofactor_prime_of_sixty_one_power {v n q : ℕ} (hv : 0 < v) (bal : 61*sigma 1 v = 65*v)
    (pos : 0 < n) (prime : q.Prime) (big : 65 < q) (power : powMod 61 n q = 1)
    (len : n ∣ v.factorization 61+1) : q ∈ v.primeFactors := by
  have eq : 61^n ≡ 1 [MOD q] := by
    change 61^n % q = 1 % q
    rw [← powMod_def, power, Nat.mod_eq_of_lt (by omega : 1 < q)]
  have dvd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 61))).mp eq.symm
  rw [← geom_sum_mul_of_one_le (by decide : 1 ≤ 61)] at dvd
  have geom := (prime.dvd_mul.mp dvd).resolve_right (fun away =>
    (Nat.le_of_dvd (by decide : 0 < 61-1) away).not_gt (by omega))
  have cop := prime.coprime_iff_not_dvd.mpr (fun away => (Nat.le_of_dvd (by decide : 0 < 65) away).not_gt big)
  have len' : (n-1)+1 ∣ v.factorization 61+1 := by simpa only [Nat.sub_add_cancel pos] using len
  apply sixty_one_output_mem_of_length (e := n-1) hv bal len' prime cop
  simpa only [Nat.sub_add_cancel pos] using geom

/-- Every matching published row forces its output into any 65/61 cofactor. -/
theorem cofactor_ochem_length_forces_prime {v : ℕ} (hv : 0 < v) (bal : 61*sigma 1 v = 65*v)
    {r : ℕ × ℕ} (row : r ∈ ochemLengthRows) (len : r.1 ∣ v.factorization 61+1) :
    r.2 ∈ v.primeFactors := by
  obtain ⟨pos,big,_,power⟩ := row_data r row
  have prime := row_prime row
  exact cofactor_prime_of_sixty_one_power hv bal pos prime big power len

/-- The sixteen published factors exclude length multiples at every support size. -/
theorem five_thirds_ochem_length_excluded {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    {r : ℕ × ℕ} (row : r ∈ ochemLengthRows) : ¬r.1 ∣ d.factorization 61+1 := by
  obtain ⟨v,_,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  rw [same]
  intro len
  obtain ⟨_,big,res,_⟩ := row_data r row
  have eq := hs _ (cofactor_ochem_length_forces_prime hv bal row len) res
  omega

/-- The prime lengths left after incorporating the additional published factors. -/
@[expose] def publishedFactorCandidates : List ℕ :=
  rankPrimeLengthCandidates.filter (fun n => !(ochemLengthRows.map Prod.fst).contains n)

theorem five_thirds_sixty_one_length_mem_published_candidates {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) :
    d.factorization 61+1 ∈ publishedFactorCandidates := by
  have no : d.factorization 61+1 ∉ ochemLengthRows.map Prod.fst := by
    intro mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    exact five_thirds_ochem_length_excluded hd h hc hr (eq ▸ dvd_refl _)
  exact List.mem_filter.mpr ⟨five_thirds_sixty_one_length_mem_rank_candidates hd h hc small, by simp [no]⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
/-- The remaining list contains 401 entries including both endpoints. -/
theorem published_factor_candidates_count :
    publishedFactorCandidates.length = 401 ∧ 233 ∈ publishedFactorCandidates ∧
    11003 ∈ publishedFactorCandidates := by decide +kernel

theorem published_factor_candidates_distinct_prime :
    publishedFactorCandidates.Nodup ∧ ∀ n ∈ publishedFactorCandidates, Nat.Prime n :=
  ⟨rank_prime_lengths_distinct_prime.1.filter _, fun n mem =>
    rank_prime_lengths_distinct_prime.2 n (List.mem_filter.mp mem).1⟩

end OddPerfect.FiveThirds
