module

public import OddPerfect.FiveThirdsBoundedExponent
import all OddPerfect.FiveThirdsSixtyOneLengths
import OddPerfect.SizeIndex160.Primes05
import OddPerfect.SizeIndex160.Primes13
import OddPerfect.SizeIndex160.Primes18
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime

/-!
# Small prime divisors of the length at 61

BRANCH_MAP: A1. Closure: a composite length at most 21533 has a prime
divisor below 147. The remaining residue-one outputs in the base-61
Cunningham tables rule out ten divisors. At 43 and 67 the two large
outputs cannot supply the required eighteenth power of 61.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private theorem output7_prime : Nat.Prime 52379047267 := by
  exact IndexComponent.Size160.bankLeaf84.prime_of_contains IndexComponent.Size160.bankLeaf84_valid
    (by decide +kernel)

private theorem output37_prime : Nat.Prime 19013087418896543607659206142267856546797091624826498592389251997 := by
  exact IndexComponent.Size160.bankLeaf171.prime_of_contains IndexComponent.Size160.bankLeaf171_valid
    (by decide +kernel)

private theorem output61_prime : Nat.Prime 343625872243632312073 := by
  primality (cert := .witnesses [
    .lucas {root := 5, primeFactors := [2, 3, 61, 234717125849475623]},
    .lucas {root := 5, primeFactors := [2, 31, 3785760094346381]},
    .lucas {root := 2, primeFactors := [2, 5, 37, 43, 5737, 20738057]},
    .lucas {root := 5, primeFactors := [2, 3, 239]},
    .lucas {root := 3, primeFactors := [2, 37, 70061]},
    .lucas {root := 2, primeFactors := [2, 5, 31, 113]}])

private theorem output109_prime : Nat.Prime 766632033136916300581 := by
  primality (cert := .witnesses [
    .lucas {root := 6, primeFactors := [2, 3, 5, 109, 117222023415430627]},
    .lucas {root := 3, primeFactors := [2, 3, 7, 11, 67, 4729, 800798261]},
    .lucas {root := 17, primeFactors := [2, 3, 197]},
    .lucas {root := 2, primeFactors := [2, 5, 17, 2355289]},
    .lucas {root := 7, primeFactors := [2, 3, 13, 7549]},
    .lucas {root := 2, primeFactors := [2, 3, 17, 37]}])

private theorem output139_prime : Nat.Prime 80152748443 := by
  primality (cert := .witnesses [
    .lucas {root := 5, primeFactors := [2, 3, 13, 139, 189559]},
    .lucas {root := 3, primeFactors := [2, 3, 10531]},
    .lucas {root := 3, primeFactors := [2, 3, 5, 13]}])

private theorem output43A_prime : Nat.Prime 5956707000538571084106691363703 := by
  exact IndexComponent.Size160.bankLeaf153.prime_of_contains IndexComponent.Size160.bankLeaf153_valid
    (by decide +kernel)

private theorem output43B_prime : Nat.Prime 164446796105869041894952007169259881366870041 := by
  primality (cert := .witnesses [
    .lucas {root := 3, primeFactors := [2, 5, 17, 43, 83, 191, 10781, 523997, 62798423616706318891426001]},
    .lucas {root := 10, primeFactors := [2, 5, 7, 11]},
    .lucas {root := 2, primeFactors := [2, 11, 11909]},
    .lucas {root := 2, primeFactors := [2, 13, 229]},
    .lucas {root := 3, primeFactors := [2, 5, 40277, 779581691991785869]},
    .lucas {root := 2, primeFactors := [2, 10069]},
    .lucas {root := 2, primeFactors := [2, 3, 839]},
    .lucas {root := 6, primeFactors := [2, 3, 6196843, 10483586723]},
    .lucas {root := 3, primeFactors := [2, 3, 344269]},
    .lucas {root := 2, primeFactors := [2, 3, 73, 131]},
    .lucas {root := 2, primeFactors := [2, 7, 107, 6998389]},
    .lucas {root := 2, primeFactors := [2, 3, 233, 2503]},
    .lucas {root := 3, primeFactors := [2, 3, 139]}])

private theorem output67A_prime : Nat.Prime 5672941282190938732295369523461 := by
  primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2, 5, 13, 67, 6883489, 47309843892020739467]},
    .lucas {root := 22, primeFactors := [2, 3, 31, 257]},
    .lucas {root := 2, primeFactors := [2, 580563839, 40744738747]},
    .lucas {root := 7, primeFactors := [2, 17, 23, 742409]},
    .lucas {root := 3, primeFactors := [2, 92801]},
    .lucas {root := 3, primeFactors := [2, 5, 29]},
    .lucas {root := 2, primeFactors := [2, 3, 17, 19, 241, 359]}])

private theorem output67B_prime : Nat.Prime 7525224795311420974568704601033981 := by
  primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2, 5, 37, 67, 6317, 61583, 390158647291500024671]},
    .lucas {root := 2, primeFactors := [2, 1579]},
    .lucas {root := 3, primeFactors := [2, 3, 263]},
    .lucas {root := 5, primeFactors := [2, 41, 751]},
    .lucas {root := 13, primeFactors := [2, 5, 19, 534431, 3842341789103]},
    .lucas {root := 7, primeFactors := [2, 5, 13, 4111]},
    .lucas {root := 12, primeFactors := [2, 3, 5, 137]},
    .lucas {root := 5, primeFactors := [2, 40459, 47484389]},
    .lucas {root := 2, primeFactors := [2, 3, 11, 613]},
    .lucas {root := 2, primeFactors := [2, 7, 1695871]},
    .lucas {root := 3, primeFactors := [2, 3, 5, 11, 571]}])

/-- A prime congruent to one modulo three in each of the ten geometric sums. -/
@[expose] def smallLengthRows : List (ℕ × ℕ) :=
  [(7, 52379047267),
   (37, 19013087418896543607659206142267856546797091624826498592389251997),
   (61, 343625872243632312073),
   (73, 439),
   (79, 15643),
   (97, 1747),
   (103, 3709),
   (109, 766632033136916300581),
   (127, 9907),
   (139, 80152748443)]

private theorem row_prime (r : ℕ × ℕ) (mem : r ∈ smallLengthRows) : Nat.Prime r.2 := by
  simp only [smallLengthRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact output7_prime
  · exact output37_prime
  · exact output61_prime
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact output109_prime
  · norm_num
  · exact output139_prime

set_option maxRecDepth 4000 in
private theorem row_data : ∀ r ∈ smallLengthRows, 0 < r.1 ∧ r.2 % 3 = 1 ∧ r.2 ≠ 61 ∧
    ¬r.2 ∣ 65 ∧ r.2 ∣ ∑ i ∈ range r.1, (61:ℕ)^i := by decide +kernel

theorem small_length_row_excluded {v m q : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (row : (m,q) ∈ smallLengthRows) :
    ¬m ∣ v.factorization 61 + 1 := by
  obtain ⟨pos, res, ne, cop, div⟩ := row_data _ row
  apply length_excludes_output hv h hs pos (row_prime _ row) res ne cop
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61), Nat.sub_add_cancel pos]
  exact div

private theorem two_large_outputs {d m a b : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (small : (5*d).primeFactors.card ≤ 11)
    (pos : 0 < m) (pa : Nat.Prime a) (pb : Nat.Prime b) (ne : a ≠ b)
    (data : ∀ q ∈ [a,b], 10^17 < q ∧ ¬q ∣ 65 ∧ ¬61^18 ∣ q^5-1 ∧ q ∣ ∑ i ∈ range m, (61:ℕ)^i) :
    ¬m ∣ d.factorization 61 + 1 := by
  intro len
  obtain ⟨v,decomp,hv,bal,_,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  rw [same] at len
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv bal).2.2.2, hv.ne'⟩
  have comp : sigma 1 (61 ^ v.factorization 61) ∣ sigma 1 v := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hv.ne']
    exact dvd_prod_of_mem _ h61
  have chain := (sigma_dvd_of_length_dvd (by decide : Nat.Prime 61) pos len).trans comp
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61), Nat.sub_add_cancel pos] at chain
  have big := five_thirds_at_most_two_primes_above_ten_pow_seventeen hd h hc small
  let S := (5*d).primeFactors.filter (fun q => 10^17 < q)
  have hdvd : v ∣ 5*d := (decomp ▸ dvd_mul_left v (3^2*13^2)).trans (dvd_mul_left d 5)
  have mem {q : ℕ} (prime : Nat.Prime q) (occur : q ∈ [a,b]) : q ∈ S := by
    obtain ⟨large, away, _, out⟩ := data q occur
    have dv := (prime.dvd_mul.mp (show q ∣ 65*v from bal ▸ dvd_mul_of_dvd_right (out.trans chain) 61)).resolve_left away
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,dv.trans hdvd,by positivity⟩,large⟩
  have ha := mem pa (by simp)
  have hb := mem pb (by simp)
  obtain ⟨p,hp,gt,_,_,lift,_,_⟩ := five_thirds_large_eighteenth_lift_of_card_le_eleven hd h hc small
  have hpS : p ∈ S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left d 5), by positivity⟩,
    (by decide : 10^17 < 10^32).trans gt⟩
  have ap : a ≠ p := fun eq => (data a (by simp)).2.2.1 (eq ▸ lift)
  have bp : b ≠ p := fun eq => (data b (by simp)).2.2.1 (eq ▸ lift)
  have sub : ({a,b,p} : Finset ℕ) ⊆ S := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> assumption
  have n := (card_le_card sub).trans big
  simp [Finset.card_insert_of_notMem, ne,ap,bp] at n

/-- The two large nonsuppliers at length 43 would require three large primes. -/
theorem five_thirds_length_43_excluded {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (small : (5*d).primeFactors.card ≤ 11) :
    ¬43 ∣ d.factorization 61 + 1 := by
  apply two_large_outputs hd h hc small (by decide) output43A_prime output43B_prime (by decide)
  decide +kernel

/-- The two large nonsuppliers at length 67 would require three large primes. -/
theorem five_thirds_length_67_excluded {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (small : (5*d).primeFactors.card ≤ 11) :
    ¬67 ∣ d.factorization 61 + 1 := by
  apply two_large_outputs hd h hc small (by decide) output67A_prime output67B_prime (by decide)
  decide +kernel

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private theorem small_primes_complete : ∀ i : Fin 147, Nat.Prime i.val → i.val ∈ smallPrimes := by
  decide +kernel

/-- Five is the only possible least prime divisor of a composite length in
the two-residue eleven-prime family. -/
theorem five_thirds_sixty_one_prime_length_of_five_not_dvd {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) (five : ¬5 ∣ d.factorization 61 + 1) :
    Nat.Prime (d.factorization 61+1) := by
  obtain ⟨lower,upper,residue⟩ := five_thirds_sixty_one_bounded_exponent hd h hc small
  by_contra composite
  let L := d.factorization 61+1
  let r := L.minFac
  have sq : r^2 ≤ L := Nat.minFac_sq_le_self (by dsimp [L]; omega) composite
  have lt : r < 147 := by
    by_contra! large
    have high : 147^2 ≤ r^2 := Nat.pow_le_pow_left large 2
    change _ ≤ d.factorization 61+1 at sq
    omega
  have prime : Nat.Prime r := Nat.minFac_prime (by dsimp [L]; omega)
  have cover := small_primes_complete ⟨r,lt⟩ prime
  have div : r ∣ d.factorization 61+1 := Nat.minFac_dvd L
  obtain ⟨v,_,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have dv := same ▸ div
  change r ∣ v.factorization 61+1 at dv
  obtain ⟨h11,h17⟩ := sixty_one_length_exclusions hv bal hs
  obtain ⟨h13,h59,h71⟩ := sixty_one_lengths_thirteen_fifty_nine_seventy_one hv bal hs
  obtain ⟨h19,h83,h89,h101⟩ := sixty_one_lengths_nineteen_eighty_three_eighty_nine_one_o_one hv bal hs
  change r ∈ smallPrimes at cover
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at cover
  clear_value r
  rcases cover with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;> subst r
  · omega
  · omega
  · exact five div
  · exact small_length_row_excluded (q := 52379047267) hv bal hs (by decide) dv
  · exact h11 dv
  · exact h13 dv
  · exact h17 dv
  · exact h19 dv
  · exact sixty_one_further_length_exclusions hv bal hs (by decide) dv
  · exact sixty_one_further_length_exclusions hv bal hs (by decide) dv
  · exact sixty_one_excluded_length_through_185 (q := 1489) hv bal hs (by decide) dv
  · exact small_length_row_excluded (q := 19013087418896543607659206142267856546797091624826498592389251997) hv bal hs (by decide) dv
  · exact sixty_one_further_length_exclusions hv bal hs (by decide) dv
  · exact five_thirds_length_43_excluded hd h hc small div
  · exact sixty_one_further_length_exclusions hv bal hs (by decide) dv
  · have := five_thirds_card_ge_twelve_of_length_fifty_three hd h hc div
    omega
  · exact h59 dv
  · exact small_length_row_excluded (q := 343625872243632312073) hv bal hs (by decide) dv
  · exact five_thirds_length_67_excluded hd h hc small div
  · exact h71 dv
  · exact small_length_row_excluded (q := 439) hv bal hs (by decide) dv
  · exact small_length_row_excluded (q := 15643) hv bal hs (by decide) dv
  · exact h83 dv
  · exact h89 dv
  · exact small_length_row_excluded (q := 1747) hv bal hs (by decide) dv
  · exact h101 dv
  · exact small_length_row_excluded (q := 3709) hv bal hs (by decide) dv
  · exact five_thirds_length_107_excluded hd h hc small div
  · exact small_length_row_excluded (q := 766632033136916300581) hv bal hs (by decide) dv
  · exact sixty_one_excluded_length_through_185 (q := 6209803) hv bal hs (by decide) dv
  · exact small_length_row_excluded (q := 9907) hv bal hs (by decide) dv
  · exact sixty_one_excluded_length_through_185 (q := largeLength131Factor) hv bal hs (by decide) dv
  · exact sixty_one_excluded_length_through_185 (q := 312446311) hv bal hs (by decide) dv
  · exact small_length_row_excluded (q := 80152748443) hv bal hs (by decide) dv

end OddPerfect.FiveThirds
