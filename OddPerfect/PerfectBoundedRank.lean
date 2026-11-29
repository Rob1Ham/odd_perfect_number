module

public import OddPerfect.PerfectBrunTail
public import OddPerfect.PerfectBoundedHeadGap
public import OddPerfect.Euler
public import OddPerfect.TothAbundancy

/-!
# Bounding the Kth selected prime of an odd perfect number

BRANCH_MAP: ROOT. Bound the Kth selected prime for fixed K and a fixed number
of exceptions using a uniform gap for the proper head.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- A proper subproduct with uniformly bounded size and bounded gap below two
forces enough of the selected components into a common finite interval. -/
theorem bounded_rank_of_head_gap (h K : ℕ)
    (gap : ∃ δ : ℚ, 0<δ ∧ ∀ {N : ℕ}, Odd N → N.Perfect → ∀ H : Finset ℕ,
        H ⊂ N.primeFactors → H.card≤h+K →
        (∏ x ∈ H, componentAbundancy x (N.factorization x))≤2-δ) :
    ∃ B : ℕ, ∀ N : ℕ, Odd N → N.Perfect → ∀ S ⊆ lengthThreeComponents N,
      (N.primeFactors \ S).card≤h → K≤S.card → K≤(S.filter (· ≤ B)).card := by
  obtain ⟨δ,δpos,head⟩ := gap
  obtain ⟨B,tail⟩ := perfect_length_three_abundancy_tail (δ/2) (by positivity)
  refine ⟨B,fun N odd perf S sel exc size => ?_⟩
  by_contra! few
  let X := N.primeFactors
  let L := S.filter (B < ·)
  let H := X \ L
  let A := fun x => componentAbundancy x (N.factorization x)
  have inX : S⊆X := fun x hx => (mem_filter.mp (sel hx)).1
  change (X \ S).card≤h at exc
  have LX : L⊆X := fun x hx => inX (mem_filter.mp hx).1
  have sCount : L.card+(S.filter (· ≤ B)).card=S.card := by
    simpa [L,not_lt] using S.card_filter_add_card_filter_not (B < ·)
  have hcard : H.card≤h+K := by
    have count := card_sdiff_add_card_eq_card LX
    have comp := card_sdiff_add_card_eq_card inX
    change H.card+L.card=X.card at count
    omega
  have proper : H⊂X := (ssubset_iff_of_subset (sdiff_subset : H⊆X)).mpr (by
    have : L.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx⟩ := this
    exact ⟨x,LX hx,fun hit => (mem_sdiff.mp hit).2 hx⟩)
  have subTail : L⊆(lengthThreeComponents N).filter (B < ·) := fun x hx =>
    mem_filter.mpr ⟨sel (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have lsmall : L.prod A < 1+δ/2 := (prod_le_prod_of_subset_of_one_le₀ subTail
    (fun _ _ => zero_le_one.trans (one_le_componentAbundancy _ _))
    (fun _ _ _ => one_le_componentAbundancy _ _)).trans_lt (tail N perf)
  have hsmall := head odd perf H proper hcard
  change H.prod A ≤ 2-δ at hsmall
  have hpos : 0 < H.prod A := prod_pos fun _ _ => zero_lt_one.trans_le (one_le_componentAbundancy _ _)
  have capped : H.prod A * L.prod A < (2-δ)*(1+δ/2) :=
    (mul_lt_mul_of_pos_left lsmall hpos).trans_le (mul_le_mul_of_nonneg_right hsmall (by positivity))
  have balance := prod_sdiff (f:=A) LX
  change H.prod A * L.prod A = X.prod A at balance
  have exactIndex : X.prod A=2 := by
    change (∏ x ∈ N.primeFactors, componentAbundancy x (N.factorization x)) = 2
    rw [← OddPerfect.Toth.sigma_ratio_product perf.2, sigma_one_apply,
      (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf, Nat.cast_mul]
    field_simp [show (N:ℚ)≠0 by exact_mod_cast perf.2.ne']
    norm_num
  rw [balance,exactIndex] at capped
  nlinarith [sq_nonneg δ]

/-- If at most h prime divisors lie outside the selected set, the Kth
smallest selected base, whenever present, lies below a bound depending only
on h and K. All exponent lengths in the set are divisible by three. -/
theorem bounded_rank_length_three_components (h K : ℕ) :
    ∃ B : ℕ, ∀ N : ℕ, Odd N → N.Perfect → ∀ S ⊆ lengthThreeComponents N,
      (N.primeFactors \ S).card≤h → K≤S.card → K≤(S.filter (· ≤ B)).card :=
  bounded_rank_of_head_gap h K (OddPerfect.bounded_proper_head_gap_rat _)

/-- For any fixed cap on prime exponents of four or more, every fixed rank
of exponent-two primes has a universal finite upper bound whenever it occurs.
The Euler prime and the exceptional exponents may vary freely. -/
theorem bounded_rank_square_divisors (h K : ℕ) :
    ∃ B : ℕ, ∀ N : ℕ, Odd N → N.Perfect →
      (N.primeFactors.filter fun x => 4≤N.factorization x).card≤h →
      K≤(N.primeFactors.filter fun x => N.factorization x=2).card →
      K≤(N.primeFactors.filter fun x => N.factorization x=2 ∧ x≤B).card := by
  obtain ⟨B,bound⟩ := bounded_rank_length_three_components (h+1) K
  refine ⟨B,fun N odd perf high size => ?_⟩
  let S := N.primeFactors.filter fun x => N.factorization x=2
  let P := N.primeFactors.filter fun x => 4≤N.factorization x
  have sel : S⊆lengthThreeComponents N := by
    intro x hx
    obtain ⟨xp,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xp,by rw [e]⟩
  obtain ⟨q,_,_,_,ev⟩ := OddPerfect.euler_exponents odd perf
  have covered : N.primeFactors \ S ⊆ insert q P := by
    intro x hx
    obtain ⟨xp,ns⟩ := mem_sdiff.mp hx
    by_cases eq : x=q
    · exact mem_insert.mpr (Or.inl eq)
    apply mem_insert_of_mem
    have pos := (Nat.prime_of_mem_primeFactors xp).factorization_pos_of_dvd perf.2.ne' (Nat.dvd_of_mem_primeFactors xp)
    have ne : N.factorization x ≠ 2 := fun e => ns (mem_filter.mpr ⟨xp,e⟩)
    obtain ⟨j,hj⟩ := ev x eq
    exact mem_filter.mpr ⟨xp,by omega⟩
  have cap : (N.primeFactors \ S).card≤h+1 :=
    (card_le_card covered).trans ((card_insert_le q P).trans (Nat.add_le_add_right high _))
  exact (by simpa only [S,filter_filter] using bound N odd perf S sel cap size)

end OddPerfect.FiveThirds
