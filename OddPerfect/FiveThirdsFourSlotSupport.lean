module

public import OddPerfect.FiveThirdsFourSlotCertificates
public import OddPerfect.FiveThirdsSmallNonsupplier
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import all OddPerfect.FiveThirdsLength53Intervals
import all OddPerfect.FiveThirdsFiftyTwo

/-!
# A third-large-prime bound for the five-thirds cofactor

BRANCH_MAP: A1.
Closure: In the two-residue branch with at most eleven prime factors in
the odd perfect number, exclude every support with three primes above 10^17.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset FourSlotGrid FourSlotCertificates

private theorem cofactor_height_of_small {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (small : v.primeFactors.card ≤ 8) :
    106 ≤ v.factorization 61 := by
  let d := 3^2*13^2*v
  have hd : 0 < d := Nat.mul_pos (by decide) hv
  have bal := ((FiveThirdsCofactor.cohen_exact_components_iff hd).mpr ⟨v,rfl,h⟩).1
  have card := cofactor_support_card_add_three (d := d) hv h rfl
  have sup : (d.primeFactors.filter (fun p => p%3=1)) ⊆ ({13,61} : Finset ℕ) := by
    intro p hp
    obtain ⟨mem,res⟩ := mem_filter.mp hp
    change p ∈ (3^2*13^2*v).primeFactors at mem
    rw [Nat.primeFactors_mul (by decide) hv.ne',
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
      Nat.prime_three.primeFactors, (by decide : Nat.Prime 13).primeFactors] at mem
    rcases mem_union.mp mem with fixed | free
    · simp only [mem_union, mem_insert, mem_singleton] at fixed ⊢
      omega
    · simp [hs p free res]
  have bound := five_thirds_sixty_one_ge_one_hundred_six_of_card_le_eleven hd bal
    ((card_le_card sup).trans (by decide)) (by omega)
  change 106 ≤ (3^2*13^2*v).factorization 61 at bound
  rw [Nat.factorization_mul (by decide) hv.ne', Finsupp.add_apply,
    show (3^2*13^2 : ℕ).factorization 61 = 0 from
      Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add] at bound
  exact bound

/-- Every positive cofactor of index 65/61 whose sole prime one modulo three
is 61 and whose support has size at most eight has at most two primes above
10^17. All prime powers, including both large ones, have unrestricted size. -/
theorem cofactor_at_most_two_primes_above_ten_pow_seventeen {v : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (small : v.primeFactors.card ≤ 8) : (v.primeFactors.filter (fun p => 10^17 < p)).card ≤ 2 := by
  by_contra! many
  obtain ⟨G,selected,three⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
  have large {p} (hp : p ∈ G) : K < p := (mem_filter.mp (selected hp)).2
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv h).2.2.2, hv.ne'⟩
  have fixed : ({61} : Finset ℕ) ⊆ v.primeFactors := singleton_subset_iff.mpr h61
  have gs : G ⊆ v.primeFactors \ {61} := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_filter.mp (selected hp)).1, ?_⟩
    rintro hm
    exact (large hp).not_ge ((mem_singleton.mp hm) ▸ (by decide : 61 ≤ K))
  have height := cofactor_height_of_small hv h hs small
  have le10 : ∀ p ∈ ({61} : Finset ℕ), 10 ≤ v.factorization p := by
    intro p hp
    rw [mem_singleton.mp hp]
    omega
  obtain ⟨xs,sorted,len,free,lower,upper⟩ := FortyOneThreeLarge.interval_input
    (C := K) (by decide) hv h {61} G (fun _ => 10) fixed le10 gs (fun _ hp => large hp) three small
  simp only [card_singleton,prod_singleton] at len lower upper
  let prod := (xs.map (fun p => componentAbundancy p (v.factorization p))).prod
  have nn : 0 ≤ prod := zero_le_one.trans (Length53Intervals.prod_one_le (v.factorization ·) xs)
  have mulstep {a b : ℚ} {i j : ℕ} (ha : a ≤ val i) (hb : b ≤ val j) (bn : 0 ≤ b) :
      a*b ≤ val (hiTimes i j) := (mul_le_mul ha hb bn (val_nonneg _)).trans (le_hiTimes i j)
  have kpos : 0 ≤ primeAbundancyLimit K := by decide +kernel
  have kceil := limit_le_lim (p := K) (by decide)
  have bound := mulstep (mulstep (mulstep (limit_le_lim (p := 61) (by decide)) kceil kpos)
    kceil kpos) kceil kpos
  have top : primeAbundancyLimit 61 * primeAbundancyLimit K^3 ≤ val (startUpper 10) := by
    simpa only [startUpper, ite_eq_right (by decide : ¬10<10), pow_succ, pow_zero, one_mul, mul_assoc]
      using bound
  have good {p} (hp : p ∈ xs) := mem_sdiff.mp (free p hp)
  have residue {p} (hp : p ∈ xs) := FortyOneThreeLarge.basic_residues hv h hs (good hp).1
    (fun eq => (good hp).2 (mem_singleton.mpr eq))
  apply FourSlotSearch.iCheck_sound (v.factorization ·) sorted
    (fun p hp => by have := (residue hp).1; omega)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (good hp).1,(residue hp).1,(residue hp).2.2,
      cofactor_exponents_mod_six hv h hs (good hp).1⟩) rfl (checkedTen (by omega))
  · exact (mul_le_mul_of_nonneg_right (lowH_le (p := 61) (by decide) 10) nn).trans lower
  · exact upper.trans (mul_le_mul_of_nonneg_right top nn)

/-- The same bound counts the primes in the original odd perfect number 5d. -/
theorem five_thirds_at_most_two_primes_above_ten_pow_seventeen {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) :
    ((5*d).primeFactors.filter (fun p => 10^17 < p)).card ≤ 2 := by
  obtain ⟨v,rfl,hv,bal,hs,_⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have card := cofactor_support_card_add_three hv bal rfl
  have upper := cofactor_at_most_two_primes_above_ten_pow_seventeen hv bal hs (by omega)
  apply le_trans (card_le_card _) upper
  intro p hp
  obtain ⟨mem,gt⟩ := mem_filter.mp hp
  rw [← Nat.mul_assoc, Nat.primeFactors_mul (by decide) hv.ne'] at mem
  refine mem_filter.mpr ⟨(mem_union.mp mem).resolve_left (fun tiny => ?_),gt⟩
  have le := Nat.le_of_dvd (by decide : 0 < 5*(3^2*13^2)) (Nat.dvd_of_mem_primeFactors tiny)
  omega

end OddPerfect.FiveThirds
