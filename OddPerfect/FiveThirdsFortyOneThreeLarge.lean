module

public import OddPerfect.FiveThirdsMordell
public import OddPerfect.FiveThirdsFortyOneThreeLargeIntervals
public import OddPerfect.FiveThirdsLength107
public import OddPerfect.FiveThirdsEighteenCopyControl
import all OddPerfect.FiveThirdsFiftyTwo
import OddPerfect.TothAbundancy
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum.Prime

/-!
# Three large primes cannot accompany 41 in a small cofactor

BRANCH_MAP: A1.
Closure: Exclude every two-residue-prime cofactor containing 41 and three
distinct primes above 10^18 when its support has size at most eight and its
exponent at 61 is at least 106.
-/

public section
namespace OddPerfect.FiveThirds
namespace FortyOneThreeLarge
open ArithmeticFunction Finset

private abbrev K := 10^18
private abbrev I := componentAbundancy
private abbrev H := primeAbundancyLimit

private theorem four_le {v p : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (hp : p ∈ v.primeFactors) :
    4 ≤ v.factorization p := by
  have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hv.ne'
    (Nat.dvd_of_mem_primeFactors hp)
  have mod := cofactor_exponents_mod_six hv h hs hp
  omega

private theorem exact_product {v : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65*v) :
    (65/61 : ℚ) = ∏ p ∈ v.primeFactors, I p (v.factorization p) := by
  rw [← OddPerfect.Toth.sigma_ratio_product hv]
  apply (div_eq_div_iff (by norm_num) (by exact_mod_cast hv.ne')).mpr
  exact_mod_cast (show 65*v = sigma 1 v * 61 by simpa [Nat.mul_comm 61] using h.symm)

private theorem floor_product {v : ℕ} (S : Finset ℕ) (e : ℕ → ℕ)
    (sub : S ⊆ v.primeFactors) (low : ∀ p ∈ S, e p ≤ v.factorization p) :
    (∏ p ∈ S, I p (e p)) ≤ ∏ p ∈ S, I p (v.factorization p) := by
  apply prod_le_prod₀ (fun p _ => zero_le_one.trans (one_le_componentAbundancy p _))
  intro p hp
  exact (componentAbundancy_strictMono (Nat.prime_of_mem_primeFactors (sub hp)).pos).monotone (low p hp)

private theorem actual_output {v p q e : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65*v)
    (hp : p ∈ v.primeFactors) (he : v.factorization p = e) (hq : q.Prime)
    (escape : ¬q ∣ 65) (out : q ∣ ∑ i ∈ range (e+1), p^i) : q ∈ v.primeFactors := by
  have full := component_divides hv hp
  rw [he, sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)] at full
  exact Nat.mem_primeFactors.mpr ⟨hq, (hq.dvd_mul.mp
    (h ▸ dvd_mul_of_dvd_right (out.trans full) 61)).resolve_left escape, hv.ne'⟩

private theorem no_twenty_nine {v : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (h61 : 61 ∈ v.primeFactors) (h41 : 41 ∈ v.primeFactors) : 29 ∉ v.primeFactors := by
  intro h29
  let S : Finset ℕ := {61,41,29}
  have sub : S ⊆ v.primeFactors := by
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have lower := floor_product S (fun _ => 4) sub (fun p hp => four_le hv h hs (sub hp))
  have rest := prod_le_prod_of_subset_of_one_le₀ (f := fun p => I p (v.factorization p)) sub
    (fun p _ => zero_le_one.trans (one_le_componentAbundancy p _))
    (fun p _ _ => one_le_componentAbundancy p _)
  have excess : (65/61 : ℚ) < ∏ p ∈ S, I p 4 := by
    simp only [S, prod_insert (by decide : 61 ∉ ({41,29} : Finset ℕ)),
      prod_insert (by decide : 41 ∉ ({29} : Finset ℕ)), prod_singleton]
    unfold I componentAbundancy
    decide +kernel
  exact excess.not_ge (lower.trans (rest.trans (exact_product hv h).ge))

private theorem exceptional_floor {v p : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (h61 : 61 ∈ v.primeFactors) (h41 : 41 ∈ v.primeFactors) (hp : p ∈ v.primeFactors)
    (which : p=47 ∨ p=53) : 10 ≤ v.factorization p := by
  by_contra! low
  have bound := four_le hv h hs hp
  have mod := cofactor_exponents_mod_six hv h hs hp
  have eps : v.factorization p = 4 ∨ v.factorization p = 6 := by omega
  have reject {q e : ℕ} (he : v.factorization p = e) (hq : q.Prime) (hq3 : q%3=1)
      (hn : q≠61) (escape : ¬q ∣ 65) (out : q ∣ ∑ i ∈ range (e+1), p^i) : False :=
    hn (hs _ (actual_output hv h hp he hq escape out) hq3)
  rcases which with rfl | rfl
  · rcases eps with he | he
    · exact reject he (q := 31) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact reject he (q := 43) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rcases eps with he | he
    · exact reject he (q := 5581) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    · exact no_twenty_nine hv h hs h61 h41
        (actual_output hv h hp he (q := 29) (by decide) (by decide) (by decide))

set_option maxHeartbeats 800000 in
private theorem interval_input {v C : ℕ} (cutoff : 1 < C) (hv : 0 < v) (h : 61 * sigma 1 v = 65*v)
    (S G : Finset ℕ) (e : ℕ → ℕ) (fixed : S ⊆ v.primeFactors)
    (lower : ∀ p ∈ S, e p ≤ v.factorization p) (gs : G ⊆ v.primeFactors \ S)
    (large : ∀ p ∈ G, C < p) (three : G.card = 3) (small : v.primeFactors.card ≤ 8) :
    ∃ xs : List ℕ, xs.Pairwise (· < ·) ∧ xs.length + S.card ≤ 5 ∧
      (∀ p ∈ xs, p ∈ v.primeFactors \ S) ∧
      (∏ p ∈ S, I p (e p)) * (xs.map (fun p => I p (v.factorization p))).prod ≤ (65/61 : ℚ) ∧
      (65/61 : ℚ) ≤ S.prod H * H C ^ 3 * (xs.map (fun p => I p (v.factorization p))).prod := by
  let R := (v.primeFactors \ S) \ G
  let f := fun p => I p (v.factorization p)
  have subset := sdiff_subset (s := v.primeFactors) (t := S)
  have gsub := gs.trans subset
  have fn (p : ℕ) : 0 ≤ f p := zero_le_one.trans (one_le_componentAbundancy p _)
  have one (P : Finset ℕ) : 1 ≤ P.prod f := one_le_prod₀ (fun p _ => one_le_componentAbundancy p _)
  have nonneg (P : Finset ℕ) := zero_le_one.trans (one P)
  have ceil {p} (hp : p ∈ v.primeFactors) : f p ≤ H p := by
    have gt := (Nat.prime_of_mem_primeFactors hp).one_lt
    simpa [f, I, H, primeAbundancyLimit, Nat.cast_sub gt.le] using (componentAbundancy_lt_limit gt _).le
  have fixedUpper : S.prod f ≤ S.prod H := prod_le_prod₀ (fun p _ => fn p) (fun p hp => ceil (fixed hp))
  have largeUpper : G.prod f ≤ H C ^ 3 := calc
    _ ≤ ∏ _p ∈ G, H C := prod_le_prod₀ (fun p _ => fn p) (fun p hp =>
      (ceil (gsub hp)).trans (primeAbundancyLimit_antitone cutoff (large p hp).le))
    _ = _ := by simp [three]
  have full : (65/61 : ℚ) = v.primeFactors.prod f := exact_product hv h
  have outer : (v.primeFactors \ S).prod f * S.prod f = v.primeFactors.prod f := prod_sdiff fixed
  have inner : R.prod f * G.prod f = (v.primeFactors \ S).prod f := prod_sdiff gs
  have eqn := full.trans (outer.symm.trans (congrArg (· * S.prod f) inner.symm))
  have perm : ((R.sort).map f).prod = R.prod f :=
    ((R.sort_perm_toList (· ≤ ·)).map f).prod_eq.trans (prod_map_toList R f)
  refine ⟨R.sort, (sortedLT_sort R).pairwise, ?_, ?_, ?_, ?_⟩
  · simp only [length_sort, R, card_sdiff_of_subset gs, card_sdiff_of_subset fixed]
    have := card_le_card gs
    rw [card_sdiff_of_subset fixed] at this
    have := card_le_card fixed
    omega
  · intro p hp
    exact (mem_sdiff.mp ((R.mem_sort (· ≤ ·)).mp hp)).1
  · let bottom := S.prod (fun p => I p (e p))
    have floor : bottom ≤ S.prod f := floor_product S e fixed lower
    have grow := le_mul_of_one_le_right (nonneg R) (one G)
    have a := mul_le_mul_of_nonneg_right floor (nonneg R)
    have b := mul_le_mul_of_nonneg_right grow (nonneg S)
    exact (congrArg (bottom * ·) perm).le.trans
      (a.trans ((mul_comm (S.prod f) (R.prod f)).le.trans (b.trans eqn.ge)))
  · have a := mul_le_mul fixedUpper largeUpper (nonneg G) ((nonneg S).trans fixedUpper)
    have b := mul_le_mul_of_nonneg_right a (nonneg R)
    have swap (r g s : ℚ) : r*g*s = s*g*r := by ring
    exact eqn.le.trans ((swap _ _ _).le.trans
      (b.trans (congrArg (S.prod H * H C ^ 3 * ·) perm).ge))

private theorem basic_residues {v p : ℕ} (hv : 0 < v) (h : 61 * sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (hp : p ∈ v.primeFactors) (ne : p ≠ 61) :
    p%6=5 ∧ p%5≠0 ∧ 4 ≤ v.factorization p := by
  have cop := (FiveThirdsCofactor.cofactor_shape hv h).2.2.1
  have avoid (r : ℕ) (pr : r.Prime) (div : r ∣ 2*3*5*13) : ¬r ∣ p :=
    pr.coprime_iff_not_dvd.mp ((cop.coprime_dvd_left div).coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp))
  have h2 := avoid 2 (by decide) (by decide)
  have h3 := avoid 3 (by decide) (by decide)
  have h5 := avoid 5 (by decide) (by decide)
  have h1 : p%3 ≠ 1 := fun eq => ne (hs p hp eq)
  exact ⟨by omega,by omega,four_le hv h hs hp⟩

private theorem pair_product (f : ℕ → ℚ) :
    ({61,41} : Finset ℕ).prod f = f 61 * f 41 := by
  rw [prod_insert (by decide : 61 ∉ ({41} : Finset ℕ)),prod_singleton]

private theorem triple_product (f : ℕ → ℚ) :
    ({61,41,579281} : Finset ℕ).prod f = f 61 * f 41 * f 579281 := by
  rw [prod_insert (by decide : 61 ∉ ({41,579281} : Finset ℕ)),
    prod_insert (by decide : 41 ∉ ({579281} : Finset ℕ)),prod_singleton,mul_assoc]

end FortyOneThreeLarge
open FortyOneThreeLarge ArithmeticFunction Finset

/-- In a cofactor with at most eight prime divisors, 41 and an exponent of at
least 106 at 61 leave room for at most two primes larger than 10^18. -/
theorem forty_one_at_most_two_large_primes {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (h106 : 106 ≤ v.factorization 61) (small : v.primeFactors.card ≤ 8)
    (h41 : 41 ∈ v.primeFactors) : (v.primeFactors.filter (fun p => 10^18 < p)).card ≤ 2 := by
  by_contra! many
  obtain ⟨G, selected, three⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
  have large {p} (hp : p ∈ G) : K < p := (mem_filter.mp (selected hp)).2
  have gs (S : Finset ℕ) (tiny : ∀ p ∈ S, p ≤ K) : G ⊆ v.primeFactors \ S := by
    intro p hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp (selected hp)).1, fun hm => (large hp).not_ge (tiny _ hm)⟩
  have h61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (FiveThirdsCofactor.cofactor_shape hv h).2.2.2, hv.ne'⟩
  by_cases fourth : v.factorization 41 = 4
  · have forced : 579281 ∈ v.primeFactors := actual_output hv h h41 fourth
      (by norm_num) (by decide) (by decide)
    let S : Finset ℕ := {61,41,579281}
    have fixed : S ⊆ v.primeFactors := by
      intro p hp
      simp only [S,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    have tiny : ∀ p ∈ S, p ≤ K := by
      intro p hp
      simp only [S,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    obtain ⟨xs,sort,len,free,lo,hi⟩ := interval_input (C := K) (by decide) hv h S G (fun _ => 4) fixed
      (fun p hp => four_le hv h hs (fixed hp)) (gs S tiny) (fun _ hp => large hp) three small
    rw [show S.card = 3 by decide] at len
    rw [show S = {61,41,579281} by rfl, triple_product] at lo hi
    refine forty_one_fifth_three_large_intervals (v.factorization ·) sort ?_ (by omega) lo hi
    intro p hp
    obtain ⟨mem,away⟩ := mem_sdiff.mp (free p hp)
    exact basic_residues hv h hs mem (fun eq => away (by simp [S,eq]))
  · have bound := four_le hv h hs h41
    have mod := cofactor_exponents_mod_six hv h hs h41
    have six : 6 ≤ v.factorization 41 := by omega
    let S : Finset ℕ := {61,41}
    let e := fun p : ℕ => if p=61 then 106 else 6
    have fixed : S ⊆ v.primeFactors := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hm
      · exact h61
      · exact mem_singleton.mp hm ▸ h41
    have tiny : ∀ p ∈ S, p ≤ K := by
      intro p hp
      simp only [S,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide
    have low : ∀ p ∈ S, e p ≤ v.factorization p := by
      intro p hp
      simp only [S,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact h106
      · exact six
    obtain ⟨xs,sort,len,free,lo,hi⟩ := interval_input (C := K) (by decide) hv h S G e fixed low
      (gs S tiny) (fun _ hp => large hp) three small
    rw [show S.card = 2 by decide] at len
    rw [show S = {61,41} by rfl, pair_product] at lo hi
    refine forty_one_three_large_intervals (v.factorization ·) sort ?_ (by omega) lo hi
    intro p hp
    obtain ⟨mem,away⟩ := mem_sdiff.mp (free p hp)
    obtain ⟨h6,h5,h4⟩ := basic_residues hv h hs mem (fun eq => away (by simp [S,eq]))
    exact ⟨h6,h5,h4,exceptional_floor hv h hs h61 h41 mem⟩

/-- At a multiple of 107 in the length at 61, the named eighteen-copy
supplier cannot have length divisible by five. Its required outputs would
put 41 alongside three distinct primes larger than 10^18. -/
theorem eighteen_copy_supplier_excluded_at_length_107 {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (small : v.primeFactors.card ≤ 8) (len : 107 ∣ v.factorization 61+1)
    (hp : eighteenCopySupplier ∈ v.primeFactors) : ¬5 ∣ v.factorization eighteenCopySupplier+1 := by
  intro five
  obtain ⟨prime,targetPrime,_,_,_,_,_,_,value⟩ := checked_eighteen_copy_component
  have block := (IndexComponent.sigma_dvd_of_length_dvd (e := 4) prime five).trans
    (component_divides hv hp)
  rw [value, mul_assoc] at block
  have both := (dvd_mul_left (41*eighteenCopyTarget) (61^18)).trans block
  have div := (show Nat.Coprime (41*eighteenCopyTarget) 65 by decide).dvd_of_dvd_mul_left
    (h ▸ dvd_mul_of_dvd_right both 61)
  have h41 := Nat.mem_primeFactors.mpr
    ⟨(by decide : Nat.Prime 41), (dvd_mul_right 41 eighteenCopyTarget).trans div, hv.ne'⟩
  have target := Nat.mem_primeFactors.mpr
    ⟨targetPrime, (dvd_mul_left eighteenCopyTarget 41).trans div, hv.ne'⟩
  have output := length_one_hundred_seven_forces_prime hv h len
  have sub : ({eighteenCopySupplier,eighteenCopyTarget,length107Output} : Finset ℕ) ⊆
      v.primeFactors.filter (fun q => 10^18 < q) := by
    intro q member
    simp only [mem_insert,mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hp,by decide⟩
    · exact mem_filter.mpr ⟨target,by decide⟩
    · exact mem_filter.mpr ⟨output,by decide⟩
  have lower := card_le_card sub
  have three : ({eighteenCopySupplier,eighteenCopyTarget,length107Output} : Finset ℕ).card = 3 := by decide
  have exp := Nat.le_of_dvd (Nat.succ_pos _) len
  have upper := forty_one_at_most_two_large_primes hv h hs (by omega) small h41
  omega

end OddPerfect.FiveThirds
