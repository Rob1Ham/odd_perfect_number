module

public import OddPerfect.PerfectSquareCanonical
import OddPerfect.SizeBound300
import all OddPerfect.PerfectSquareTailBound
import Mathlib.Data.Rat.Lemmas

/-!
# Valuations and immediate reconstruction of a three-free square tail

BRANCH_MAP: ROOT.
Closure: In the three-free odd perfect branch eliminate every hidden square
component by reconstructing U directly as the product of p² over p dividing
σ(S) with p two modulo three and p not dividing 2S. If that one product fails
exact balance no completion exists.
-/

public section

namespace OddPerfect.SquareTail

open ArithmeticFunction Finset

/-- No prime two modulo three can be supplied by any of the square components. -/
theorem inert_not_dvd_tail_sigma {U r : ℕ} (hU : 0<U)
    (hSq : ∀ p∈U.primeFactors, U.factorization p=2) (hr : r.Prime) (hr3 : r%3=2) :
    ¬r ∣ sigma 1 U := by
  intro hd
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hU.ne'] at hd
  obtain ⟨p,hp,hcomp⟩ := (hr.prime.dvd_finsetProd_iff _).mp hd
  rw [hSq p hp] at hcomp
  exact FiveThirds.two_mod_three_not_dvd_square_sigma hr hr3 (Nat.prime_of_mem_primeFactors hp) hcomp

/-- At an odd prime two modulo three, the specified divisor sum accounts for
the entire valuation of the perfect product, whether or not three occurs. -/
theorem inert_sigma_valuation {S U r : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hp : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (hr : r.Prime) (hrOdd : Odd r) (hr3 : r%3=2) :
    (sigma 1 S).factorization r=S.factorization r+U.factorization r := by
  have hd := congrArg (fun n : ℕ => n.factorization r) (perfect_balance hS hU hc hp)
  change (sigma 1 S*sigma 1 U).factorization r=((2*S)*U).factorization r at hd
  have h2 : ¬r ∣ 2 := fun d =>
    hrOdd.not_two_dvd_nat (((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d) ▸ dvd_rfl)
  rw [Nat.factorization_mul (sigma_pos 1 _ hS.ne').ne' (sigma_pos 1 _ hU.ne').ne', Finsupp.add_apply,
    Nat.factorization_mul (Nat.mul_pos (by decide : 0<2) hS).ne' hU.ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide) hS.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2,
    Nat.factorization_eq_zero_of_not_dvd (inert_not_dvd_tail_sigma hU hSq hr hr3),
    zero_add,add_zero] at hd
  exact hd

/-- Divisibility of the specified part by r decides which of the two possible
valuation restrictions applies. -/
theorem inert_sigma_valuation_cases {S U r : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hp : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (hr : r.Prime) (hrOdd : Odd r) (hr3 : r%3=2) :
    (sigma 1 S).factorization r =
      if r∣S then S.factorization r else if r∣U then 2 else 0 := by
  rw [inert_sigma_valuation hS hU hc hp hSq hr hrOdd hr3]
  by_cases h : r∣S
  · have hnot := hr.coprime_iff_not_dvd.mp (hc.coprime_dvd_left h)
    rw [ite_eq_left h,Nat.factorization_eq_zero_of_not_dvd hnot,add_zero]
  · rw [ite_eq_right h,Nat.factorization_eq_zero_of_not_dvd h,zero_add]
    by_cases hu : r∣U
    · rw [ite_eq_left hu,hSq r (Nat.mem_primeFactors.mpr ⟨hr,hu,hU.ne'⟩)]
    · rw [ite_eq_right hu,Nat.factorization_eq_zero_of_not_dvd hu]

/-- A mismatch visible in S alone excludes every coprime square-tail
completion, with no restriction on the three-part of the product. -/
theorem no_perfect_completion_of_inert_mismatch {S U r : ℕ} (hS : 0<S) (hU : 0<U)
    (hc : S.Coprime U) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (hr : r.Prime) (hrOdd : Odd r) (hr3 : r%3=2)
    (hbad : (r∣S ∧ (sigma 1 S).factorization r≠S.factorization r) ∨
      (¬r∣S ∧ (sigma 1 S).factorization r≠0 ∧ (sigma 1 S).factorization r≠2)) :
    ¬(S*U).Perfect := by
  intro hp
  have hv := inert_sigma_valuation_cases hS hU hc hp hSq hr hrOdd hr3
  rcases hbad with ⟨hd,hn⟩ | ⟨hd,h0,h2⟩
  · rw [ite_eq_left hd] at hv
    exact hn hv
  · rw [ite_eq_right hd] at hv
    split at hv
    · exact h2 hv
    · exact h0 hv

private theorem tail_primes_two_mod_three {S U : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hp : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (h3 : ¬3∣S*U) {p : ℕ} (hm : p∈U.primeFactors) : p%3=2 := by
  have bal := perfect_balance hS hU hc hp
  rw [Nat.mul_assoc] at bal
  have hno : ¬3∣sigma 1 U := by
    intro hd
    have ht := dvd_mul_of_dvd_right hd (sigma 1 S)
    rw [bal] at ht
    exact h3 ((Nat.prime_three.dvd_mul.mp ht).resolve_left (by decide))
  have count := one_mod_three_card_le_sigma hU hSq
  rw [Nat.factorization_eq_zero_of_not_dvd hno] at count
  have h1 : p%3≠1 := by
    intro h1
    have pos := card_pos.mpr (show (U.primeFactors.filter fun p => p%3=1).Nonempty from
      ⟨p,mem_filter.mpr ⟨hm,h1⟩⟩)
    omega
  have h0 : ¬3∣p := fun hd =>
    h3 ((hd.trans (Nat.dvd_of_mem_primeFactors hm)).trans (dvd_mul_left U S))
  omega

/-- In the three-free branch the square tail already realizes its abundancy
index in lowest terms. Oddness of the product is unnecessary for this fact. -/
theorem threeFree_tail_coprime_sigma {S U : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hp : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (h3 : ¬3∣S*U) : U.Coprime (sigma 1 U) := by
  apply Nat.coprime_of_dvd
  intro p pr hd hσ
  have hm := Nat.mem_primeFactors.mpr ⟨pr,hd,hU.ne'⟩
  exact inert_not_dvd_tail_sigma hU hSq pr (tail_primes_two_mod_three hS hU hc hp hSq h3 hm) hσ

private theorem nat_ratio_denominator {a b : ℕ} (hb : 0<b) :
    ((a:ℚ)/b).den=b/(Nat.gcd a b) := by
  calc
    _ = (mkRat (a:ℤ) b).den := by rw [Rat.mkRat_eq_div,Int.cast_natCast]
    _ = _ := by simp [Rat.den_mkRat,hb.ne',Nat.gcd_comm]

/-- The whole square tail in a three-free perfect product is exactly the
reduced denominator computed from the specified part. This includes even products. -/
theorem threeFree_tail_eq_denominator {S U : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hp : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (h3 : ¬3∣S*U) :
    U=(((2*S : ℕ):ℚ)/(sigma 1 S:ℕ)).den ∧ U=sigma 1 S/(Nat.gcd (2*S) (sigma 1 S)) := by
  have huσ := threeFree_tail_coprime_sigma hS hU hc hp hSq h3
  have hi : (((2*S:ℕ):ℚ)/(sigma 1 S:ℕ))=(sigma 1 U:ℚ)/U := by
    apply (div_eq_div_iff (by exact_mod_cast (sigma_pos 1 _ hS.ne').ne') (by exact_mod_cast hU.ne')).mpr
    exact_mod_cast (show (2*S)*U=sigma 1 U*sigma 1 S by
      rw [←perfect_balance hS hU hc hp,Nat.mul_comm (sigma 1 S)])
  have he : U=(((2*S:ℕ):ℚ)/(sigma 1 S:ℕ)).den := by
    rw [hi,nat_ratio_denominator hU,huσ.symm.gcd_eq_one,Nat.div_one]
  exact ⟨he,he.trans (nat_ratio_denominator (sigma_pos 1 _ hS.ne'))⟩

/-- In the reverse ratio σ(S)/S the denominator is σ(U), which is odd
and coprime to U even when the perfect product is even. -/
theorem threeFree_tail_sigma_eq_div_gcd {S U : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hp : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (h3 : ¬3∣S*U) : sigma 1 U=S/(Nat.gcd S (sigma 1 S)) := by
  have huσ := threeFree_tail_coprime_sigma hS hU hc hp hSq h3
  have htwo := Nat.prime_two.coprime_iff_not_dvd.mpr
    (inert_not_dvd_tail_sigma hU hSq Nat.prime_two (by decide))
  have hred : (2*U).Coprime (sigma 1 U) := htwo.mul_left huσ
  have hi : ((sigma 1 S:ℚ)/S)=(((2*U:ℕ):ℚ)/(sigma 1 U:ℕ)) := by
    apply (div_eq_div_iff (by exact_mod_cast hS.ne') (by exact_mod_cast (sigma_pos 1 _ hU.ne').ne')).mpr
    exact_mod_cast (show sigma 1 S*sigma 1 U=(2*U)*S by
      simpa only [Nat.mul_assoc,Nat.mul_comm S U] using perfect_balance hS hU hc hp)
  calc
    sigma 1 U = ((sigma 1 S:ℚ)/S).den := by
      rw [hi,nat_ratio_denominator (sigma_pos 1 _ hU.ne'),hred.gcd_eq_one,Nat.div_one]
    _ = _ := by rw [nat_ratio_denominator hS,Nat.gcd_comm]

theorem threeFree_tail_sigma_dvd_specified {S U : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hp : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (h3 : ¬3∣S*U) : sigma 1 U ∣ S := by
  rw [threeFree_tail_sigma_eq_div_gcd hS hU hc hp hSq h3]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left S (sigma 1 S))

/-- The tail is strictly smaller than any nontrivial specified part in a
three-free perfect completion. The empty tail is included. -/
theorem threeFree_tail_lt_specified {S U : ℕ} (hS : 1<S) (hU : 0<U) (hc : S.Coprime U)
    (hp : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (h3 : ¬3∣S*U) : U<S := by
  by_cases hu : U=1
  · simpa only [hu] using hS
  have hS0 : 0<S := by omega
  exact (self_lt_sigma_of_one_lt (by omega : 1<U)).trans_le (Nat.le_of_dvd hS0
    (threeFree_tail_sigma_dvd_specified hS0 hU hc hp hSq h3))

/-- In an odd three-free perfect completion, the bound of Brent, Cohen and
te Riele forces every valid nontrivial specified part above ten to the 150th. -/
theorem threeFree_specified_gt_ten_pow_150 {S U : ℕ} (hS : 1<S) (hU : 0<U)
    (hc : S.Coprime U) (ho : Odd (S*U)) (hp : (S*U).Perfect)
    (hSq : ∀ p∈U.primeFactors, U.factorization p=2) (h3 : ¬3∣S*U) : 10^150<S := by
  have hlarge := ten_pow_three_hundred_lt_of_odd_perfect ho hp
  have hUS := threeFree_tail_lt_specified hS hU hc hp hSq h3
  by_contra! hsmall
  have hub := Nat.mul_le_mul hsmall (hUS.le.trans hsmall)
  rw [←pow_add,show (150:ℕ)+150=300 by decide] at hub
  exact hlarge.not_ge hub

/-- The actual canonical part of every three-free odd perfect number exceeds
ten to the 150th. -/
theorem threeFree_fixedPart_gt_ten_pow_150 {N : ℕ} (ho : Odd N) (hp : N.Perfect)
    (h3 : ¬3∣N) : 10^150<fixedPart N := by
  have hfix := fixedPart_gt_one_of_odd_perfect ho hp
  have prod := fixedPart_mul_squarePart ho.pos.ne'
  exact threeFree_specified_gt_ten_pow_150 hfix (squarePart_pos N) (fixedPart_coprime_squarePart N)
    (by rwa [prod]) (by rwa [prod]) (fun _ hm => squarePart_all_two hm) (by rwa [prod])

/-- The forced square bases computed entirely from S. -/
@[expose] def threeFreeTailPrimes (S : ℕ) : Finset ℕ :=
  (squarePrefixSigma S).primeFactors.filter fun p => p%3=2 ∧ ¬p∣2*S

/-- The explicit square-tail candidate for a three-free odd perfect product. -/
@[expose] def threeFreeSquareTail (S : ℕ) : ℕ := ∏ p∈threeFreeTailPrimes S, p^2

theorem threeFree_tail_primeFactors {S U : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hp : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (ho : Odd (S*U)) (h3 : ¬3∣S*U) : U.primeFactors=threeFreeTailPrimes S := by
  unfold threeFreeTailPrimes
  rw [squarePrefixSigma_eq hS]
  ext p
  constructor
  · intro hm
    have pr := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have p3 := tail_primes_two_mod_three hS hU hc hp hSq h3 hm
    have h2 : ¬p∣2 := by
      intro hd2
      obtain rfl := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hd2
      exact ho.not_two_dvd_nat (hd.trans (dvd_mul_left U S))
    have hns := pr.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hd).symm
    have hsup := two_mod_three_mem_denominator (sigma_pos 1 _ hS.ne') hU
      (perfect_balance hS hU hc hp) hSq hm p3
    exact mem_filter.mpr ⟨hsup,p3,fun hmul => (pr.dvd_mul.mp hmul).elim h2 hns⟩
  · intro hm
    obtain ⟨hσ,_,hn⟩ := mem_filter.mp hm
    have pr := Nat.prime_of_mem_primeFactors hσ
    have hd := dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hσ) (sigma 1 U)
    rw [perfect_balance hS hU hc hp] at hd
    exact Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_mul.mp hd).resolve_left hn,hU.ne'⟩

/-- Every three-free odd perfect completion has exactly this square tail. -/
theorem threeFree_tail_eq_product {S U : ℕ} (hS : 0<S) (hU : 0<U) (hc : S.Coprime U)
    (hp : (S*U).Perfect) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (ho : Odd (S*U)) (h3 : ¬3∣S*U) : U=threeFreeSquareTail S := by
  calc
    U = ∏ p∈U.primeFactors, p^U.factorization p := Nat.prod_primeFactors_pow_factorization hU.ne'
    _ = ∏ p∈U.primeFactors, p^2 := prod_congr rfl fun p hm => by rw [hSq p hm]
    _ = threeFreeSquareTail S := by rw [threeFree_tail_primeFactors hS hU hc hp hSq ho h3]; rfl

/-- Failure of the explicit candidate's balance excludes all three-free odd
perfect square-tail completions of the specified part. -/
theorem threeFree_not_perfect_of_failed_balance {S : ℕ} (hS : 0<S)
    (hfail : sigma 1 S*sigma 1 (threeFreeSquareTail S)≠(2*S)*threeFreeSquareTail S)
    {U : ℕ} (hU : 0<U) (hc : S.Coprime U) (hSq : ∀ p∈U.primeFactors, U.factorization p=2)
    (ho : Odd (S*U)) (h3 : ¬3∣S*U) : ¬(S*U).Perfect := by
  intro hp
  have he := threeFree_tail_eq_product hS hU hc hp hSq ho h3
  exact hfail (he ▸ perfect_balance hS hU hc hp)

/-- The first input forces two odd square bases. For S=7 the odd-tail product
is empty, while the rational denominator is the even tail of 28. -/
theorem threeFree_tail_controls :
    threeFreeSquareTail 109=3025 ∧ threeFreeSquareTail 7=1 ∧
      (((2*7:ℕ):ℚ)/(squarePrefixSigma 7:ℕ)).den=4 := by
  decide +kernel

end OddPerfect.SquareTail
