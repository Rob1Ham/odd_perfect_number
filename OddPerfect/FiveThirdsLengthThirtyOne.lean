module

public import OddPerfect.FiveThirdsSmallSupport
public import OddPerfect.FiveThirdsReturnLengths
public import OddPerfect.FiveThirdsIntervalInput
public import OddPerfect.FiveThirdsIntervalCover
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# Why a short 21491-component needs ten distinct residual primes

BRANCH_MAP: A1.
Closure: a length divisible by 31 fixes three further prime divisors. With
at most nine residual primes, all possible products of the remaining three
components miss the target abundancy. This raises the external demand to 51.
-/
public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset SpoofBox IntervalCheck

private theorem forced_output {u q : ℕ} (hu : u ≠ 0) (h : ResidualBalance u)
    (h31 : 31 ∣ u.factorization 21491 + 1) (hq : q.Prime)
    (hn : ¬q ∣ 13*61^3) (hn1 : ((21491 : ℕ) : ZMod q) ≠ 1) (hz : ((21491 : ℕ) : ZMod q)^31 = 1) :
    q ∈ u.primeFactors := by
  have prime : Nat.Prime 21491 := by norm_num
  have hr := Nat.mem_primeFactors.mpr ⟨prime,(FiveThirdsCofactor.residual_forced_primes h).2,hu⟩
  have hd : q ∣ sigma 1 (21491^u.factorization 21491) := by
    rw [sigma_one_apply, dvd_sum_divisors_prime_pow_iff prime hq, ite_eq_right hn1]
    exact (orderOf_dvd_of_pow_eq_one hz).trans h31
  have hs : q ∣ sigma 1 u := by
    rw [(isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hu]
    exact hd.trans (dvd_prod_of_mem _ hr)
  exact Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp
    (h ▸ dvd_mul_of_dvd_right hs (131*21491))).resolve_left hn,hu⟩

private def norm : Ratio := ⟨2815321,2950753⟩
private def low : Ratio :=
  mulR (mulR (mulR (mulR (mulR norm (Ratio.geometric 131 10)) (Ratio.geometric 21491 28))
    (Ratio.geometric 311 4)) (Ratio.geometric 2357 4)) (Ratio.geometric 47367629 4)
private def high : Ratio :=
  mulR (mulR (mulR (mulR (mulR (mulR norm (Ratio.limit 131)) (Ratio.limit 21491))
    (Ratio.limit 7000000000000)) (Ratio.limit 311)) (Ratio.limit 2357)) (Ratio.limit 47367629)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
private theorem checked (k : Fin 4) :
    partialIndexCheck (choices false) (fun _ => false) k.val 28 low high [] = true := by
  obtain ⟨k,hk⟩ := k
  change partialIndexCheck _ _ k 28 low high [] = true
  interval_cases k <;> decide +kernel

private theorem mul_value (A B : Ratio) : (mulR A B).value = A.value * B.value := by
  simp only [mulR,Ratio.value,Nat.cast_mul,div_mul_div_comm]

private theorem low_val : low.value = (2815321/2950753 : ℚ) *
    componentAbundancy 131 10 * componentAbundancy 21491 28 * componentAbundancy 311 4 *
    componentAbundancy 2357 4 * componentAbundancy 47367629 4 := by
  simp only [low,mul_value,geometric_value (by decide : 1<131),geometric_value (by decide : 1<21491),
    geometric_value (by decide : 1<311),geometric_value (by decide : 1<2357),
    geometric_value (by decide : 1<47367629)]
  rfl

private theorem high_val : high.value = (2815321/2950753 : ℚ) * primeAbundancyLimit 131 *
    primeAbundancyLimit 21491 * primeAbundancyLimit 7000000000000 * primeAbundancyLimit 311 *
    primeAbundancyLimit 2357 * primeAbundancyLimit 47367629 := by
  simp only [high,mul_value]
  rfl

private theorem triple {a b c A B C t : ℚ} (az : 0≤a) (bz : 0≤b) (cz : 0≤c)
    (tz : 0≤t) (ha : a≤A) (hb : b≤B) (hc : c≤C) :
    a*(b*(c*t)) ≤ A*(B*(C*t)) :=
  mul_le_mul ha (mul_le_mul hb (mul_le_mul_of_nonneg_right hc tz)
    (mul_nonneg cz tz) (bz.trans hb)) (mul_nonneg bz (mul_nonneg cz tz)) (az.trans ha)

/-- All exponents and all prime sizes are allowed in the nine-prime exclusion. -/
theorem residual_not_length_thirty_one_of_card_le_nine {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) (hk : u.primeFactors.card ≤ 9) :
    ¬31 ∣ u.factorization 21491 + 1 := by
  intro h31
  obtain ⟨P,hP,hbig⟩ := residual_large_prime_of_card_le_nine hu hsq h hs hk
  let l := freeBases u P
  have h1 : 311 ∈ l := mem_freeBases.mpr
    ⟨forced_output hu h h31 (by norm_num) (by decide) (by decide) (by decide),by decide,by decide, by omega⟩
  have h2 : 2357 ∈ l := mem_freeBases.mpr
    ⟨forced_output hu h h31 (by norm_num) (by decide) (by decide) (by decide),by decide,by decide, by omega⟩
  have h3 : 47367629 ∈ l := mem_freeBases.mpr
    ⟨forced_output hu h h31 (by norm_num) (by decide) (by decide) (by decide),by decide,by decide, by omega⟩
  let xs := ((l.erase 311).erase 2357).erase 47367629
  have h2' : 2357 ∈ l.erase 311 := (List.mem_erase_of_ne (by decide)).mpr h2
  have h3' : 47367629 ∈ (l.erase 311).erase 2357 :=
    (List.mem_erase_of_ne (by decide)).mpr ((List.mem_erase_of_ne (by decide)).mpr h3)
  have perm : l.Perm (311 :: 2357 :: 47367629 :: xs) :=
    (List.perm_cons_erase h1).trans (((List.perm_cons_erase h2').trans
      ((List.perm_cons_erase h3').cons 2357)).cons 311)
  have sub : xs.Sublist l := List.erase_sublist.trans (List.erase_sublist.trans List.erase_sublist)
  have hlen := freeBases_length hu h hP (show 21491 < P by omega)
  change l.length+3=u.primeFactors.card at hlen
  have hpLen := perm.length_eq
  simp only [List.length_cons] at hpLen
  have hcap : xs.length < 4 := by omega
  let f := fun p => componentAbundancy p (u.factorization p)
  let prod := (xs.map f).prod
  have fac : (l.map f).prod = f 311 * (f 2357 * (f 47367629 * prod)) := by
    simpa [prod] using (perm.map f).prod_eq
  have adm := freeBases_admissible (P := P) hu hsq h hs
  have lower {p : ℕ} (hp : p ∈ l) : componentAbundancy p 4 ≤ f p :=
    (componentAbundancy_strictMono (adm p hp).2.1.pos).monotone (adm p hp).2.2.2.2.2.1
  have upper {p : ℕ} (hp : p ∈ l) : f p ≤ primeAbundancyLimit p := by
    have hp2 := (adm p hp).2.1.two_le
    simpa [f,primeAbundancyLimit,Nat.cast_sub (by omega : 1≤p)] using
      (componentAbundancy_lt_limit (by omega : 1<p) (u.factorization p)).le
  have fpos (p : ℕ) : 0 ≤ f p := zero_le_one.trans (one_le_componentAbundancy _ _)
  have loP (p e : ℕ) : 0 ≤ componentAbundancy p e := zero_le_one.trans (one_le_componentAbundancy _ _)
  have pp : 0 ≤ prod := List.prod_nonneg fun t ht => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    exact fpos p
  obtain ⟨lo,hi⟩ := freeBases_product_bounds hu hsq h hs hP (by decide) hbig
  change _ * (l.map f).prod < _ at lo
  change _ < _ * (l.map f).prod at hi
  rw [fac] at lo hi
  have left := triple (loP _ _) (loP _ _) (loP _ _) pp (lower h1) (lower h2) (lower h3)
  have right := triple (fpos _) (fpos _) (fpos _) pp (upper h1) (upper h2) (upper h3)
  have lo' := (mul_le_mul_of_nonneg_left left (mul_nonneg (loP 131 10) (loP 21491 28))).trans_lt lo
  have hpre : 0 ≤ primeAbundancyLimit 131 * primeAbundancyLimit 21491 *
      primeAbundancyLimit 7000000000000 := by norm_num [primeAbundancyLimit]
  have hi' := hi.trans_le (mul_le_mul_of_nonneg_left right hpre)
  have kl : low.value * prod < 1 := by rw [low_val]; linarith only [lo']
  have kh : 1 < high.value * prod := by rw [high_val]; linarith only [hi']
  have check := @partial_index_certificate _ _ (u.factorization ·) _ _ _ _ _ xs
    (checked ⟨xs.length,hcap⟩) rfl ((freeBases_sorted u P).sublist sub)
    (fun p hp => (adm p (sub.subset hp)).1)
    (fun p hp => by obtain ⟨a,b,c,d,e,g,_⟩ := adm p (sub.subset hp); exact ⟨a,b,c,d,e,by omega⟩)
    (fun p hp => choices_cover (adm p (sub.subset hp)) (by simp))
    (by decide) (by decide) kl kh
  contradiction

/-- The component divisor sums outside the two forced primes must provide
at least 51 copies of 21491 when there are at most nine residual primes. -/
theorem residual_return_demand_fifty_one {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u)
    (h : ResidualBalance u) (hs : ∀ q ∈ u.primeFactors, q%3=2) (hk : u.primeFactors.card ≤ 9) :
    51 ≤ ∑ p ∈ (u.primeFactors.erase 131).erase 21491,
      (sigma 1 (p^u.factorization p)).factorization 21491 := by
  have he := (residual_return_exponent_gap hu hsq h hs).resolve_left
    (fun h30 => residual_not_length_thirty_one_of_card_le_nine hu hsq h hs hk (by simp [h30]))
  have := residual_return_budget hu hsq h
  omega

end OddPerfect.FiveThirds
