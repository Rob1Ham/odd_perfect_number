module

public import OddPerfect.FiveThirdsReduction
public import OddPerfect.FiveThirdsIntervalInput
import all OddPerfect.FiveThirdsTwoPrimes
import OddPerfect.FiveThirdsTwentyNineTrials
import all OddPerfect.FiveThirdsTabulatedLengths
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime

/-!
# The gap in possible exponents of 29

BRANCH_MAP: A1.
Closure: Exclude the listed entire families of exponent lengths at 29 by forcing
prime divisors that violate the residual equation.

Brent–Montgomery–te Riele's Table 29− supplies the factors for all prime
lengths below 97. Length 19 has two prime outputs congruent to two modulo
three. Every other odd prime length in this range forces either 23 or a
prime one modulo three distinct from 13 and 61. In the cofactor of abundancy
65/61 the product of 23 and 29 is already too abundant.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- Pairs (prime length, forced prime divisor) at base 29. -/
@[expose] def twentyNineLengthFactors : List (ℕ × ℕ) :=
  [(3, 67), (5, 732541), (7, 7), (11, 23), (13, 148123), (17, 33505187587603), (23, 131327761273),
   (29, 58320973), (31, 137145934026139645822087), (37, 24603599107), (41, 446983), (43, 13933),
   (47, 283), (53, 10120576339526175442145754574584870487021411439410514339727583669257103),
   (59, 11415793), (61, 1831), (67, 7237), (71, 31621513293496729),
   (73, 11191001020961523818549928371589408039979), (79, 704807565957958501),
   (83, 4045711631754278358112782253069068421), (89, 1069)]

private theorem prime_outputs : ∀ r ∈ twentyNineLengthFactors, Nat.Prime r.2 := by
  simp only [twentyNineLengthFactors, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
  · norm_num
  · exact (EightTerminal.pair_trials_29_allowed 732541 (by decide)).1
  · norm_num
  · norm_num
  · exact (EightTerminal.pair_trials_29_allowed 148123 (by decide)).1
  · exact (EightTerminal.pair_trials_29_allowed 33505187587603 (by decide)).1
  · exact (EightTerminal.pair_trials_29_allowed 131327761273 (by decide)).1
  · primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 3, 29, 2069]}])
      [(by norm_num : Nat.Prime 2069)]
  · primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 3, 31, 887, 277092721278967091]},
      .lucas {root := 6, primeFactors := [2, 5, 7, 19, 10965283786267]},
      .lucas {root := 2, primeFactors := [2, 3, 258539, 7068749]},
      .lucas {root := 2, primeFactors := [2, 7, 59, 313]},
      .lucas {root := 2, primeFactors := [2, 1767187]},
      .lucas {root := 5, primeFactors := [2, 3, 31, 3167]}])
      [(by norm_num : Nat.Prime 3167)]
  · exact tabulated_primes (29, 37, 24603599107) (by decide)
  · primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 3, 23, 41, 79]}])
  · norm_num
  · norm_num
  · primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 3, 29, 53, 1087, 77027445853, 13107053911972590909080580519267363119405150467426031]},
      .lucas {root := 2, primeFactors := [2, 3, 7, 916993403]},
      .lucas {root := 2, primeFactors := [2, 13, 229, 233, 661]},
      .lucas {root := 19, primeFactors := [2, 5, 11833, 81667141, 1356322196607450670776367313307016388551]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 37, 36787]},
      .lucas {root := 6, primeFactors := [2, 3, 5, 2003, 300779, 1493599, 1116520306451200259471]},
      .lucas {root := 2, primeFactors := [2, 101, 1489]},
      .lucas {root := 3, primeFactors := [2, 3, 89, 2797]},
      .lucas {root := 11, primeFactors := [2, 5, 71, 281, 661, 8466433430977]},
      .lucas {root := 5, primeFactors := [2, 3, 14698669151]},
      .lucas {root := 19, primeFactors := [2, 5, 11, 1249, 21397]}])
      [(by norm_num : Nat.Prime 1087), (by norm_num : Nat.Prime 1249), (by norm_num : Nat.Prime 1489), (by norm_num : Nat.Prime 2003), (by norm_num : Nat.Prime 2797), (by norm_num : Nat.Prime 11833), (by norm_num : Nat.Prime 21397), (by norm_num : Nat.Prime 36787)]
  · primality (cert := .witnesses [
      .lucas {root := 10, primeFactors := [2, 3, 29, 59, 139]}])
  · norm_num
  · norm_num
  · primality (cert := .witnesses [
      .lucas {root := 39, primeFactors := [2, 3, 7, 71, 229, 3858853423]},
      .lucas {root := 3, primeFactors := [2, 3, 9851, 65287]}])
      [(by norm_num : Nat.Prime 9851), (by norm_num : Nat.Prime 65287)]
  · primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 3, 73, 25550230641464666252397096738788602831]},
      .lucas {root := 6, primeFactors := [2, 3, 5, 73, 41893, 342084397, 814096677846601208417]},
      .lucas {root := 2, primeFactors := [2, 3, 28507033]},
      .lucas {root := 15, primeFactors := [2, 3, 271, 487]},
      .lucas {root := 3, primeFactors := [2, 7, 17, 277, 330149, 2337702749]},
      .lucas {root := 2, primeFactors := [2, 7, 13, 907]},
      .lucas {root := 2, primeFactors := [2, 584425687]},
      .lucas {root := 5, primeFactors := [2, 3, 13, 2351, 3187]}])
      [(by norm_num : Nat.Prime 2351), (by norm_num : Nat.Prime 3187), (by norm_num : Nat.Prime 41893)]
  · primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 3, 5, 79, 91957, 21559871]},
      .lucas {root := 11, primeFactors := [2, 5, 19, 53, 2141]}])
      [(by norm_num : Nat.Prime 2141), (by norm_num : Nat.Prime 91957)]
  · primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 3, 5, 29, 83, 167, 167745590321404484678867535103]},
      .lucas {root := 3, primeFactors := [2, 3, 19, 14531669, 2591008447, 39080664101]},
      .lucas {root := 2, primeFactors := [2, 17, 29, 7369]},
      .lucas {root := 3, primeFactors := [2, 3, 13, 3019, 11003]},
      .lucas {root := 2, primeFactors := [2, 5, 390806641]},
      .lucas {root := 37, primeFactors := [2, 3, 5, 7, 25847]}])
      [(by norm_num : Nat.Prime 3019), (by norm_num : Nat.Prime 7369), (by norm_num : Nat.Prime 11003), (by norm_num : Nat.Prime 25847)]
  · norm_num

private theorem output_arithmetic : ∀ r ∈ twentyNineLengthFactors,
    0 < r.1 ∧ 5 < r.2 ∧ (r.2 = 23 ∨ (r.2 % 3 = 1 ∧ r.2 ≠ 13 ∧ r.2 ≠ 61)) ∧
    r.2 ∣ ∑ i ∈ range r.1, 29^i := by decide +kernel

private abbrev avoids (e : ℕ) := ∀ q : ℕ, q.Prime → 5 < q →
    (q = 23 ∨ (q%3 = 1 ∧ q ≠ 13 ∧ q ≠ 61)) → ¬q ∣ sigma 1 (29^e)

private theorem length_excluded {e ℓ q : ℕ} (bad : avoids e)
    (row : (ℓ,q) ∈ twentyNineLengthFactors) : ¬ℓ ∣ e+1 := by
  intro hlen
  obtain ⟨pos,large,hq,div⟩ := output_arithmetic _ row
  change 0 < ℓ at pos
  have short : q ∣ sigma 1 (29^(ℓ-1)) := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 29), Nat.sub_add_cancel pos]
    exact div
  apply bad q (prime_outputs _ row) large hq
  exact short.trans (sigma_dvd_of_length_dvd (by decide : Nat.Prime 29) pos hlen)

private theorem small_exponents : ∀ i : Fin 96, i.val = 0 ∨ i.val % 2 = 1 ∨ i.val = 18 ∨
    twentyNineLengthFactors.any (fun r => (i.val+1)%r.1 == 0) = true := by decide +kernel

private theorem exponent_gap {e : ℕ} (he : 0<e) (even : Even e) (bad : avoids e) :
    e=18 ∨ 96≤e := by
  by_contra! h
  obtain hz|ho|hx|rows := small_exponents ⟨e,h.2⟩
  · exact he.ne' hz
  · change e%2=1 at ho
    have := Nat.even_iff.mp even
    omega
  · exact h.1 hx
  · obtain ⟨⟨ℓ,q⟩,row,div⟩ := List.any_eq_true.mp rows
    exact length_excluded bad row (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp div))

private theorem excludes_twenty_three {d : ℕ} (hd : 0 < d) (h : 3 * sigma 1 d = 5*d)
    (h3 : d.factorization 3 = 2) (h13 : d.factorization 13 = 2) (hp : 29 ∣ d) : ¬23 ∣ d := by
  intro h23
  obtain ⟨v, decomp, eqn⟩ := (FiveThirdsCofactor.cohen_exact_components_iff hd).mp ⟨h,h3,h13⟩
  rw [decomp] at h23 hp hd
  have hv : v ≠ 0 := fun hv => by simp [hv] at hd
  have p29 := ((by decide : Nat.Prime 29).dvd_mul.mp hp).resolve_left (by decide)
  have p23 := ((by decide : Nat.Prime 23).dvd_mul.mp h23).resolve_left (by decide)
  have both := (by decide : Nat.Coprime 23 29).mul_dvd_of_dvd_of_dvd p23 p29
  have exactH : v.abundancyIndex = (65/61 : ℚ) := by
    rw [Nat.abundancyIndex, ← sigma_one_apply, div_eq_div_iff (by exact_mod_cast hv) (by norm_num)]
    exact_mod_cast (show sigma 1 v * 61 = 65*v by rwa [Nat.mul_comm (sigma 1 v)])
  have mono := Nat.abundancyIndex_le_of_dvd hv both
  rw [exactH] at mono
  exact mono.not_gt (by rw [Nat.abundancyIndex]; decide +kernel)

private theorem witness_avoids {d : ℕ} (hd : 0 < d) (h : 3 * sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (hp : 29 ∣ d) :
    avoids (d.factorization 29) := by
  obtain ⟨odd,square,_⟩ := FiveThirdsCofactor.witness_shape hd h
  obtain ⟨h3,h13,pair⟩ := five_thirds_two_prime_components odd square h hc
  have mem := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 29),hp,hd.ne'⟩
  intro q hq large bad hout
  have hqd := (hq.dvd_mul.mp (hout.trans (component_dvd_balance hd.ne' h mem))).resolve_left
    (fun h5 => by have := Nat.le_of_dvd (by decide : 0<5) h5; omega)
  rcases bad with rfl|⟨res,n13,n61⟩
  · exact excludes_twenty_three hd h h3 h13 hp hqd
  · have hm : q ∈ d.primeFactors.filter (fun t => t%3=1) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hqd,hd.ne'⟩,res⟩
    rw [pair] at hm
    simp only [mem_insert,mem_singleton] at hm
    omega

/-- In the whole two-residue-prime branch, each listed length is excluded
as a divisor of the actual component length at 29. -/
theorem twenty_nine_length_not_dvd {d ℓ q : ℕ} (hd : 0 < d) (h : 3 * sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (hp : 29 ∣ d)
    (row : (ℓ,q) ∈ twentyNineLengthFactors) : ¬ℓ ∣ d.factorization 29 + 1 :=
  length_excluded (witness_avoids hd h hc hp) row

private theorem small_primes : ∀ i : Fin 97, i.val.Prime → i.val=2 ∨ i.val=19 ∨
    twentyNineLengthFactors.any (fun r => r.1 == i.val) = true := by decide +kernel

/-- With 29 present, every prime divisor of its component length is 19 or at least 97. -/
theorem twenty_nine_length_prime_divisor {d p : ℕ} (hd : 0 < d) (h : 3 * sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun q => q%3=1)).card ≤ 2) (h29 : 29 ∣ d)
    (hp : p.Prime) (div : p ∣ d.factorization 29 + 1) : p=19 ∨ 97≤p := by
  by_contra! bad
  obtain two|hg|rows := small_primes ⟨p,bad.2⟩ hp
  · change p=2 at two
    subst p
    have ev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp
      (FiveThirdsCofactor.witness_shape hd h).2.1 29 (by decide))
    omega
  · exact bad.1 hg
  · obtain ⟨⟨ℓ,q⟩,row,eq⟩ := List.any_eq_true.mp rows
    have heq : ℓ=p := beq_iff_eq.mp eq
    subst ℓ
    exact twenty_nine_length_not_dvd hd h hc h29 row div

/-- The first possible exponent at 29 is 18, and the next is at least 96.
There is no restriction on the exponent of 61 or on the size of the support. -/
theorem five_thirds_twenty_nine_exponent_gap {d : ℕ} (hd : 0 < d) (h : 3 * sigma 1 d = 5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (hp : 29 ∣ d) :
    d.factorization 29 = 18 ∨ 96 ≤ d.factorization 29 := by
  have p : Nat.Prime 29 := by decide
  have sq := (FiveThirdsCofactor.witness_shape hd h).2.1
  exact exponent_gap (p.factorization_pos_of_dvd hd.ne' hp)
    (Nat.isSquare_iff_even_factorization.mp sq 29 p) (witness_avoids hd h hc hp)

/-- The same exponent gap in the residual cofactor of the exact-four case. -/
theorem residual_twenty_nine_exponent_gap {u : ℕ} (hu : u≠0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ p ∈ u.primeFactors, p%3=2) (hp : 29∈u.primeFactors) :
    u.factorization 29 = 18 ∨ 96 ≤ u.factorization 29 := by
  have p : Nat.Prime 29 := by decide
  apply exponent_gap (p.factorization_pos_of_dvd hu (Nat.dvd_of_mem_primeFactors hp))
    (Nat.isSquare_iff_even_factorization.mp hsq 29 p)
  intro q hq _ bad
  rcases bad with rfl|⟨res,n13,n61⟩
  · exact residual_no_forbidden_output hu h hs (fun _ => residual_prime_ge_twenty_nine hu h) hp
      hq (by decide) (by decide) (Or.inl (by decide))
  · exact residual_no_forbidden_output hu h hs (fun _ => residual_prime_ge_twenty_nine hu h) hp
      hq n13 n61 (Or.inr res)

end OddPerfect.FiveThirds
