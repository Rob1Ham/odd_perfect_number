module

public import OddPerfect.FiveThirdsSingleLowOutput
public import OddPerfect.FiveThirdsSupplierDebit
public import OddPerfect.FiveThirdsResidual233
public import OddPerfect.FiveThirdsFourBillionPrimes
public import OddPerfect.FiveThirdsPrimeLength
public import OddPerfect.FiveThirdsRankHeight
import all OddPerfect.FiveThirdsPrefixValuations
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# A length ceiling when the geometric sum has no small prime divisor

BRANCH_MAP: A1. An actual low-lift divisor and the selected supplier consume
two large-prime positions. A further high-valuation base fills the third.
If it also reaches the eighteenth lift, the low divisor must exceed 10^17,
contradicting the two-prime cap at that threshold.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

private abbrev lowerCutoff := 600000000
private abbrev valuation (p : ℕ) := (p^5-1).factorization 61

private theorem power_of_height {p k : ℕ} (prime : p.Prime) (height : k ≤ valuation p) :
    61^k ∣ p^5-1 := by
  have nz : p^5-1 ≠ 0 := by
    have := one_lt_pow₀ prime.one_lt (by decide : (5:ℕ) ≠ 0)
    omega
  exact ((by decide : Nat.Prime 61).pow_dvd_iff_le_factorization nz).mpr height

private theorem above_lower {p : ℕ} (prime : p.Prime) (high : 8 ≤ valuation p) :
    lowerCutoff < p := by
  let := ZMod.isCyclic_units_of_prime_pow 61 (by decide) (by decide) 6
  by_contra! small
  have checked : orbitCertificate (61^6) 20115543070 5 2 lowerCutoff (fun _ => true) = true := by
    decide +kernel
  exact exclude_root (by decide) (by decide) prime.one_lt prime.two_le small
    (fun _ => true) rfl checked (power_of_height prime (by omega : 6 ≤ valuation p))

private theorem triple_card {a b c : ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ({a,b,c} : Finset ℕ).card = 3 := by
  simp [ab, ac, bc]

/-- The six other cofactor primes satisfy the standard valuation budget,
with at most one exception of height at most seventeen. -/
theorem cofactor_no_small_output_valuation_bounds {v n s : ℕ} (hv : 0 < v)
    (bal : 61*sigma 1 v = 65*v) (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61)
    (small : v.primeFactors.card ≤ 8) (prime : n.Prime) (lo : 18 ≤ n) (hi : n ≤ 11057)
    (len : n ∣ v.factorization 61 + 1) (ms : s ∈ v.primeFactors)
    (large : 10^32 < s) (lift : 61^18 ∣ s^5-1)
    (noSmall : ∀ p ∈ ((61^n-1)/60).primeFactors, 10^9 < p) :
    ∃ t, (∀ p ∈ (v.primeFactors.erase 61).erase s, p ≠ t →
      ¬61 ∣ p-1 → (p^5-1).factorization 61 ≤ 7) ∧
      (t ∈ (v.primeFactors.erase 61).erase s → ¬61 ∣ t-1 → (t^5-1).factorization 61 ≤ 17) := by
  let G := (61^n-1)/60
  let F := v.primeFactors.filter (fun p => lowerCutoff < p)
  let S := (v.primeFactors.erase 61).erase s
  have cop := sixty_one_prime_length_coprime_65 prime (by omega : 13<n)
  have eqG : sixtyOneGeometricSum n = G := by
    have eq : sixtyOneGeometricSum n*60 = 61^n-1 := geom_sum_mul_of_one_le (by decide : 1≤61) _
    change _ = (61^n-1)/60
    rw [← eq, Nat.mul_div_cancel _ (by decide)]
  have gd : ∀ r ∈ G.primeFactors, r ∈ v.primeFactors := by
    intro r hr
    have div : r ∣ sixtyOneGeometricSum n := eqG ▸ Nat.dvd_of_mem_primeFactors hr
    have restore : n-1+1=n := by omega
    exact sixty_one_output_mem_of_length (e:=n-1) hv bal (restore.symm ▸ len)
      (Nat.prime_of_mem_primeFactors hr) (cop.coprime_dvd_left div) (restore.symm ▸ div)
  obtain ⟨q,mq,qdiv,_,_,low,sep⟩ := cofactor_geometric_sum_low_lift hv bal (by omega) len cop
  have nz : G ≠ 0 := by
    have sum_pos : 0 < sixtyOneGeometricSum n := by
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr (by omega),by simp⟩
    exact eqG ▸ sum_pos.ne'
  have qg : q ∈ G.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors mq, eqG ▸ qdiv, nz⟩
  have qbig := noSmall q qg
  have qs : q ≠ s := sep s lift
  have sq : s ∈ F := mem_filter.mpr ⟨ms,(by decide : lowerCutoff < 10^32).trans large⟩
  have qq : q ∈ F := mem_filter.mpr ⟨mq,(by decide : lowerCutoff < 10^9).trans qbig⟩
  have fq : ¬8 ≤ valuation q := fun h => low (power_of_height (Nat.prime_of_mem_primeFactors mq)
    (by omega : 2 ≤ valuation q))
  by_cases ex : ∃ t ∈ S, ¬61 ∣ t-1 ∧ 8 ≤ valuation t
  · obtain ⟨t,tm,tn,th⟩ := ex
    have ts : t ≠ s := ne_of_mem_erase tm
    have tv := mem_of_mem_erase (mem_of_mem_erase tm)
    have tp := Nat.prime_of_mem_primeFactors tv
    have tq : t ≠ q := fun eq => fq (eq ▸ th)
    have tt : t ∈ F := mem_filter.mpr ⟨tv,above_lower tp th⟩
    have sub : ({q,s,t} : Finset ℕ) ⊆ F := insert_subset qq (insert_subset sq (singleton_subset_iff.mpr tt))
    have count := triple_card qs tq.symm ts.symm
    have max := cofactor_at_most_three_primes_above_six_hundred_million hv bal hs small
    have cover : ({q,s,t} : Finset ℕ) = F := eq_of_subset_of_card_le sub (by simpa [count] using max)
    have cases {p : ℕ} (pm : p ∈ F) : p=q ∨ p=s ∨ p=t := by
      rw [← cover] at pm
      simpa only [mem_insert,mem_singleton] using pm
    refine ⟨t, ?_, ?_⟩
    · intro p pm ne _
      by_contra! high
      have pv := mem_of_mem_erase (mem_of_mem_erase pm)
      rcases cases (p:=p) (mem_filter.mpr ⟨pv,above_lower (Nat.prime_of_mem_primeFactors pv) high⟩)
        with same|same|same
      · exact fq (same ▸ high)
      · exact ne_of_mem_erase pm same
      · exact ne same
    · intro _ _
      by_contra! height
      have top : 61^18 ∣ t^5-1 := power_of_height tp height
      have other : ∀ r ∈ G.primeFactors, r ≠ q → 61^18 ∣ r^5-1 := by
        intro r rm diff
        have gt := noSmall r rm
        rcases (cases (p:=r) (mem_filter.mpr ⟨gd r rm,(by decide : lowerCutoff < 10^9).trans gt⟩)).resolve_left diff with same|same
        · exact same ▸ lift
        · exact same ▸ top
      have qgt := geometric_sole_low_output_large lo hi qbig qg other
      have tgt : 10^17 < t := lt_of_lt_of_le (by decide : 10^17 < 2376026742889515826)
        (high_fifth_root_size tp.pos tn ((pow_dvd_pow 61 (by decide : 11 ≤ 18)).trans top))
      let H := v.primeFactors.filter (fun p => 10^17 < p)
      have subH : ({q,s,t} : Finset ℕ) ⊆ H := insert_subset (mem_filter.mpr ⟨mq,qgt⟩)
        (insert_subset (mem_filter.mpr ⟨ms,by omega⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨tv,tgt⟩)))
      have lower := card_le_card subH
      rw [count] at lower
      exact (Nat.not_succ_le_self 2) (lower.trans
        (cofactor_at_most_two_primes_above_ten_pow_seventeen hv bal hs small))
  · refine ⟨s, ?_, ?_⟩
    · intro p pm _ nonid
      by_contra! high
      exact ex ⟨p,pm,nonid,high⟩
    · intro sm
      exact (ne_of_mem_erase sm rfl).elim

/-- Every prime divisor of the length at 61 with no geometric prime output
through a billion lies below the supplier-height ceiling. -/
theorem five_thirds_prime_length_divisor_le_2819_of_no_small_output {d n : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) (prime : n.Prime) (len : n ∣ d.factorization 61+1)
    (noSmall : ∀ p ∈ ((61^n-1)/60).primeFactors, 10^9 < p) : n ≤ 2819 := by
  by_contra! above
  obtain ⟨v,decomp,hv,bal,hs,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  obtain ⟨s,sm,large,nonid,_,lift,_⟩ := five_thirds_large_eighteenth_lift_of_card_le_eleven hd h hc small
  rw [decomp,Nat.primeFactors_mul (by decide) hv.ne',mem_union] at sm
  have sv : s ∈ v.primeFactors := sm.resolve_left (fun tiny =>
    ((by decide : 3^2*13^2 < 10^32).trans large).not_ge
      (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactors tiny)))
  have room := cofactor_support_card_add_three hv bal decomp
  have card : v.primeFactors.card ≤ 8 := by omega
  have bound := five_thirds_sixty_one_exponent_le_11056 hd h hc small
  have high := Nat.le_of_dvd (Nat.succ_pos _) len
  rw [same] at len
  obtain ⟨t,ordinary,exception⟩ := cofactor_no_small_output_valuation_bounds hv bal hs card prime
    (by omega) (by omega) len sv large lift noSmall
  have ms : s ∈ v.primeFactors.erase 61 := mem_erase.mpr ⟨by omega,sv⟩
  exact above.not_ge (SupplierHeight.length_le_2819_of_seven_seventeen hv bal hs card ms large
    nonid len ordinary exception)

/-- With no prime output through one billion, the entire exponent length
in the original witness is at most 2819. -/
theorem five_thirds_length_le_2819_of_no_small_geometric_output {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11)
    (noSmall : ∀ p ∈ ((61^(d.factorization 61+1)-1)/60).primeFactors, 10^9 < p) :
    d.factorization 61+1 ≤ 2819 :=
  five_thirds_prime_length_divisor_le_2819_of_no_small_output hd h hc small
    (five_thirds_sixty_one_prime_length hd h hc small) dvd_rfl noSmall

/-- In the eleven-prime two-residue family, if the length at 61 exceeds
2819, its geometric sum has a prime divisor at most a billion. -/
theorem five_thirds_length_above_2819_has_billion_output {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) (above : 2819 < d.factorization 61+1) :
    ∃ p ∈ ((61^(d.factorization 61+1)-1)/60).primeFactors, p ≤ 10^9 := by
  by_contra! noSmall
  exact above.not_ge (five_thirds_length_le_2819_of_no_small_geometric_output hd h hc small noSmall)

end OddPerfect.FiveThirds
