module

public import OddPerfect.FiveThirdsElevenLengthThirteen
import all OddPerfect.FiveThirdsElevenTwoLarge
import all OddPerfect.FiveThirdsElevenLengthEleven
import OddPerfect.IndexComponent
import OddPerfect.Order
import Mathlib.Tactic.Primality

/-!
# Four large exponents when seventeen divides the length at 3221

BRANCH_MAP: FIVE_THIRDS_ELEVEN_FOURTHS.
Closure: Exclude every t of residual index 3267/3221 when 17 divides the length
at 3221 and at most three primes outside 3221 have exponent at least four.

Brent, Cohen and te Riele list the factorization of the length-seventeen
component in proof-tree row 7320.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private abbrev large17 : ℕ := 326287239190608569903995432621749250292597

private theorem prime12547 : Nat.Prime 12547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 41] }])

private theorem prime22951667 : Nat.Prime 22951667 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 17, 277, 2437] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 29] }])

-- The Lucas witnesses also occur in SizeIndex160/Primes16, bankLeaf164.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem primeLarge17 : large17.Prime := by
  change Nat.Prime 326287239190608569903995432621749250292597
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 17, 59, 4363451, 46665299237, 399406387914333692209] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 13, 137] },
    .lucas { root := 2, primeFactors := [2, 431, 4973, 5443] },
    .lucas { root := 2, primeFactors := [2, 11, 113] },
    .lucas { root := 2, primeFactors := [2, 3, 907] },
    .lucas { root := 13, primeFactors := [2, 3, 2773655471627317307] },
    .lucas { root := 2, primeFactors := [2, 73, 101, 17747, 10598717963] },
    .lucas { root := 2, primeFactors := [2, 19, 467] },
    .lucas { root := 2, primeFactors := [2, 7, 23189, 32647] },
    .lucas { root := 2, primeFactors := [2, 11, 17, 31] },
    .lucas { root := 3, primeFactors := [2, 3, 5441] },
    .lucas { root := 3, primeFactors := [2, 5, 17] }])

private theorem order_ten_no_eleven {t p : ℕ} (sq : IsSquare t) (hp : p.Prime)
    (hne : (p : ZMod 11)≠1) (h2 : (p : ZMod 11)^2≠1) (h5 : (p : ZMod 11)^5≠1)
    (h10 : (p : ZMod 11)^10=1) : ¬11 ∣ sigma 1 (p^t.factorization p) := by
  have ho : orderOf (p : ZMod 11)=10 := by
    apply orderOf_eq_of_pow_and_pow_div_prime h10
    intro q hq hd
    rw [show (10:ℕ)=2*5 by decide] at hd
    rcases hq.dvd_mul.mp hd with d2 | d5
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d2
      exact h5
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp d5
      exact h2
  intro hd
  rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff hp prime11,ite_eq_right hne,ho] at hd
  have hev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp sq p hp)
  have hdiv := (by decide : 2 ∣ 10).trans hd
  omega

/-- Three named primes have exponents at least four, four, and ten. A fourth
prime outside 3221 has exponent at least four and supplies a factor of eleven. -/
theorem eleven_four_large_of_seventeen_dvd_length {t : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t) (hlen : 17 ∣ t.factorization 3221+1) :
    12547∈t.primeFactors ∧ 22951667∈t.primeFactors ∧
      326287239190608569903995432621749250292597∈t.primeFactors ∧
      4≤t.factorization 12547 ∧ 4≤t.factorization 22951667 ∧
      10≤t.factorization 326287239190608569903995432621749250292597 ∧
      ∃ p∈t.primeFactors, p≠3221 ∧ p≠12547 ∧ p≠22951667 ∧
        p≠326287239190608569903995432621749250292597 ∧ 4≤t.factorization p ∧
        11 ∣ sigma 1 (p^t.factorization p) := by
  obtain ⟨_,sq,_,h3221,_⟩ := eleven_cofactor_shape ht h
  have hm := Nat.mem_primeFactors.mpr ⟨prime3221,h3221,ht.ne'⟩
  have hs : sigma 1 (3221^16) ∣ sigma 1 (3221^t.factorization 3221) :=
    IndexComponent.sigma_dvd_of_length_dvd (e:=16) prime3221 hlen
  have hprod := hs.trans (component ht hm)
  have hfact : sigma 1 (3221^16)=1429*12547*22951667*large17 := by
    rw [sigma_one_apply_prime_pow prime3221]
    decide +kernel
  rw [hfact] at hprod
  have hforced {q : ℕ} (hq : q.Prime) (hn : ¬q ∣ 3267) (hd : q ∣ 1429*12547*22951667*large17) :
      q∈t.primeFactors := output_mem ht h hq hn (hd.trans hprod)
  have hA := hforced prime12547 (by decide +kernel) (by decide +kernel)
  have hC := hforced prime22951667 (by decide +kernel) (by decide +kernel)
  have hB := hforced primeLarge17 (by decide +kernel) (by decide +kernel)
  have a4 := four_of_not_two ht h hA (exclude_short_component (q:=19) ht h hA (by decide) (by
    rw [sigma_one_apply_prime_pow prime12547]; decide +kernel))
  have c4 := four_of_not_two ht h hC (exclude_short_component (q:=7) ht h hC (by decide) (by
    rw [sigma_one_apply_prime_pow prime22951667]; decide +kernel))
  have b2 := exclude_short_component (e:=2) (q:=7) ht h hB (by decide) (by
    rw [sigma_one_apply_prime_pow primeLarge17]; decide +kernel)
  have h31 : 31 ∣ sigma 1 (large17^4) := by rw [sigma_one_apply_prime_pow primeLarge17]; decide +kernel
  have b4 := exclude_short_component ht h hB (by decide : Nat.Prime 31 ∧ ¬31 ∣ 3267 ∧ 31<73) h31
  have b6 := exclude_short_component (e:=6) (q:=29) ht h hB (by decide) (by
    rw [sigma_one_apply_prime_pow primeLarge17]; decide +kernel)
  have b8 := exclude_short_component (e:=8) (q:=7) ht h hB (by decide) (by
    rw [sigma_one_apply_prime_pow primeLarge17]; decide +kernel)
  have beven := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp sq large17 primeLarge17)
  have bpos := primeLarge17.factorization_pos_of_dvd ht.ne' (Nat.dvd_of_mem_primeFactors hB)
  have b10 : 10≤t.factorization large17 := by omega
  have noB : ¬11 ∣ sigma 1 (large17^t.factorization large17) := by
    intro hsup
    rw [sigma_one_apply,dvd_sum_divisors_prime_pow_iff primeLarge17 prime11,
      ite_eq_right (by decide +kernel : ((large17:ℕ) : ZMod 11)≠1)] at hsup
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have ho : orderOf ((large17:ℕ) : ZMod 11)=5 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
    rw [ho] at hsup
    have hshort : sigma 1 (large17^4) ∣ sigma 1 (large17^t.factorization large17) :=
      IndexComponent.sigma_dvd_of_length_dvd (e:=4) primeLarge17 hsup
    exact small_output_excluded ht h (q:=31) (by decide) (by decide) (by decide)
      ((h31.trans hshort).trans (component ht hB))
  have noA := order_ten_no_eleven sq prime12547 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have noC := order_ten_no_eleven sq prime22951667 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨p,hp,hp3221,hp11,_,hp4⟩ := eleven_large_exponent_supplier ht h
  have hpB : p≠large17 := by rintro rfl; exact noB hp11
  exact ⟨hA,hC,hB,a4,c4,b10,p,hp,hp3221,fun eq => noA (eq ▸ hp11),
    fun eq => noC (eq ▸ hp11),hpB,hp4,hp11⟩

/-- At most three high prime exponents outside 3221 exclude the residual
equation throughout the seventeen-divisible length class. -/
theorem eleven_at_most_three_large_excluded_of_seventeen_dvd_length {t : ℕ} (ht : 0<t)
    (hlen : 17 ∣ t.factorization 3221+1)
    (hthree : (t.primeFactors.filter fun p => p≠3221 ∧ 4≤t.factorization p).card≤3) :
    3221*sigma 1 t≠3267*t := by
  intro h
  obtain ⟨hA,hC,hB,a4,c4,b10,p,hp,hp3221,hpA,hpC,hpB,hp4,_⟩ :=
    eleven_four_large_of_seventeen_dvd_length ht h hlen
  let S := t.primeFactors.filter fun q => q≠3221 ∧ 4≤t.factorization q
  have sub : ({p,12547,22951667,large17} : Finset ℕ) ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨hp,hp3221,hp4⟩,mem_filter.mpr ⟨hA,by decide,a4⟩,
      mem_filter.mpr ⟨hC,by decide +kernel,c4⟩,mem_filter.mpr ⟨hB,by decide +kernel,(by decide : 4≤10).trans b10⟩⟩
  have hpnot : p∉({12547,22951667,large17} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨hpA,hpC,hpB⟩
  have hc := card_le_card sub
  rw [card_insert_of_notMem hpnot,show ({12547,22951667,large17} : Finset ℕ).card=3 by decide +kernel] at hc
  exact (by decide : ¬3+1≤3) (hc.trans hthree)

/-- A solution with at most one high prime outside 3221 has exponent at least
eighteen at 3221. -/
theorem eleven_3221_exponent_ge_eighteen_of_single_large {t : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t)
    (honly : ∃ a, ∀ p∈t.primeFactors, p≠3221 → 4≤t.factorization p → p=a) :
    18≤t.factorization 3221 := by
  have h16 := eleven_3221_exponent_ge_sixteen_of_single_large ht h honly
  have hne : t.factorization 3221≠16 := by
    intro he
    have hl : 17 ∣ t.factorization 3221+1 := by rw [he]
    obtain ⟨hA,hC,_,a4,c4,_⟩ := eleven_four_large_of_seventeen_dvd_length ht h hl
    obtain ⟨a,ha⟩ := honly
    exact (by decide : (12547:ℕ)≠22951667)
      ((ha _ hA (by decide) a4).trans (ha _ hC (by decide +kernel) c4).symm)
  have hev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp
    (eleven_cofactor_shape ht h).2.1 3221 prime3221)
  omega

end OddPerfect.FiveThirds
