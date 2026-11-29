module

public import OddPerfect.PerfectSquareInert
import all OddPerfect.PerfectSquareInert
import all OddPerfect.PerfectSquareTailBound
import OddPerfect.SizeBound300

/-!
# Perfect completions with specified square residues

BRANCH_MAP: ROOT. When every prime of a coprime square tail is three or
two modulo three, the reduced denominator computed from the specified part
determines the entire tail, including its possible factor nine.
-/

public section

namespace OddPerfect.SquareTail

open ArithmeticFunction Finset

/-- All prime components of U are exact squares of primes zero or two modulo three. -/
@[expose] def RestrictedSquareTail (U : ℕ) : Prop :=
  ∀ p∈U.primeFactors, U.factorization p=2 ∧ p%3≠1

instance (U : ℕ) : Decidable (RestrictedSquareTail U) := by
  unfold RestrictedSquareTail
  infer_instance

private theorem three_not_dvd_restricted_component {p : ℕ} (hp : p.Prime) (hres : p%3≠1) :
    ¬3∣sigma 1 (p^2) := by
  rw [sigma_one_apply_prime_pow hp]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one]
  have hm : p%3=0 ∨ p%3=2 := by omega
  rcases hm with h0|h2
  · have he : p ≡ 0 [MOD 3] := h0
    have h := ((Nat.ModEq.refl 1).add he).add (he.pow 2)
    change (1+p+p^2)%3=1 at h
    omega
  · have he : p ≡ 2 [MOD 3] := h2
    have h := ((Nat.ModEq.refl 1).add he).add (he.pow 2)
    change (1+p+p^2)%3=1 at h
    omega

/-- The divisor sum is coprime to both two and the full restricted tail,
including when three divides the tail. -/
theorem restricted_tail_coprime_sigma {U : ℕ} (hU : 0<U) (hTail : RestrictedSquareTail U) :
    (2*U).Coprime (sigma 1 U) := by
  have hSq : ∀ p∈U.primeFactors, U.factorization p=2 := fun p hp => (hTail p hp).1
  have h3 : ¬3∣sigma 1 U := by
    intro hd
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hU.ne'] at hd
    obtain ⟨p,hm,hs⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hd
    rw [hSq p hm] at hs
    exact three_not_dvd_restricted_component (Nat.prime_of_mem_primeFactors hm) (hTail p hm).2 hs
  have hu : U.Coprime (sigma 1 U) := by
    apply Nat.coprime_of_dvd
    intro p pr hd hσ
    have hm := Nat.mem_primeFactors.mpr ⟨pr,hd,hU.ne'⟩
    have hres := (hTail p hm).2
    by_cases hdiv : 3∣p
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp hdiv
      exact h3 hσ
    · exact inert_not_dvd_tail_sigma hU hSq pr (by omega) hσ
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr
    (inert_not_dvd_tail_sigma hU hSq Nat.prime_two (by decide))).mul_left hu

private theorem denominator_of_coprime_balance {a b u v : ℕ} (hb : 0<b) (hu : 0<u)
    (h : b*v=a*u) (hc : v.Coprime u) : u=b/(Nat.gcd a b) := by
  have hi : (a:ℚ)/b=(v:ℚ)/u := by
    apply (div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast hu.ne')).mpr
    exact_mod_cast (show a*u=v*b by rw [←h,Nat.mul_comm b v])
  calc
    u = ((a:ℚ)/b).den := by rw [hi,nat_ratio_denominator hu,hc.gcd_eq_one,Nat.div_one]
    _ = _ := nat_ratio_denominator hb

/-- Both parts of the reduced ratio for a restricted square tail follow
from the specified part alone. -/
theorem restricted_tail_gcd_identities {T U : ℕ} (hT : 0<T) (hU : 0<U) (hc : T.Coprime U)
    (hp : (T*U).Perfect) (hTail : RestrictedSquareTail U) :
    U=sigma 1 T/(Nat.gcd (2*T) (sigma 1 T)) ∧ sigma 1 U=T/(Nat.gcd T (sigma 1 T)) := by
  have hred := restricted_tail_coprime_sigma hU hTail
  have bal := perfect_balance hT hU hc hp
  constructor
  · exact denominator_of_coprime_balance (sigma_pos 1 _ hT.ne') hU bal
      (hred.coprime_dvd_left (dvd_mul_left U 2)).symm
  · rw [Nat.gcd_comm]
    apply denominator_of_coprime_balance hT (sigma_pos 1 _ hU.ne') _ hred
    simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using bal.symm

theorem restricted_tail_lt_specified {T U : ℕ} (hT : 1<T) (hU : 0<U) (hc : T.Coprime U)
    (hp : (T*U).Perfect) (hTail : RestrictedSquareTail U) : U<T := by
  by_cases hu : U=1
  · simpa only [hu] using hT
  have hT0 : 0<T := by omega
  have hd : sigma 1 U ∣ T := by
    rw [(restricted_tail_gcd_identities hT0 hU hc hp hTail).2]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left T (sigma 1 T))
  exact (self_lt_sigma_of_one_lt (by omega : 1<U)).trans_le (Nat.le_of_dvd hT0 hd)

/-- The specified part of any such odd perfect product exceeds ten to the 150th. -/
theorem restricted_specified_gt_ten_pow_150 {T U : ℕ} (hT : 1<T) (hU : 0<U)
    (hc : T.Coprime U) (ho : Odd (T*U)) (hp : (T*U).Perfect) (hTail : RestrictedSquareTail U) :
    10^150<T := by
  have hlarge := ten_pow_three_hundred_lt_of_odd_perfect ho hp
  have hUT := restricted_tail_lt_specified hT hU hc hp hTail
  by_contra! hsmall
  have hub := Nat.mul_le_mul hsmall (hUT.le.trans hsmall)
  rw [←pow_add,show (150:ℕ)+150=300 by decide] at hub
  exact hlarge.not_ge hub

/-- The only possible restricted tail, calculated before checking its shape and balance. -/
@[expose] def restrictedSquareTailCandidate (T : ℕ) : ℕ :=
  let z := squarePrefixSigma T
  z/(Nat.gcd (2*T) z)

/-- A direct test of the unique gcd candidate for a perfect completion. -/
@[expose] def restrictedSquareCompletion (T : ℕ) : Option ℕ :=
  let U := restrictedSquareTailCandidate T
  if 0<U ∧ T.Coprime U ∧ RestrictedSquareTail U ∧
      squarePrefixSigma T*squarePrefixSigma U=(2*T)*U then some U else none

/-- The direct calculation accepts exactly the positive coprime restricted
tails completing the specified part to a perfect number. -/
theorem restrictedSquareCompletion_eq_some_iff {T U : ℕ} (hT : 0<T) :
    restrictedSquareCompletion T=some U ↔
      0<U ∧ T.Coprime U ∧ RestrictedSquareTail U ∧ (T*U).Perfect := by
  have bal {u : ℕ} (hu : 0<u) (hc : T.Coprime u) :
      squarePrefixSigma T*squarePrefixSigma u=(2*T)*u ↔ (T*u).Perfect := by
    rw [squarePrefixSigma_eq hT,squarePrefixSigma_eq hu,
      ←isMultiplicative_sigma.map_mul_of_coprime hc,Nat.mul_assoc,sigma_one_apply,
      Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos hT hu)]
  constructor
  · intro he
    unfold restrictedSquareCompletion at he
    dsimp only at he
    split at he
    · rename_i h
      obtain rfl := Option.some.inj he
      exact ⟨h.1,h.2.1,h.2.2.1,(bal h.1 h.2.1).mp h.2.2.2⟩
    · contradiction
  · rintro ⟨hu,hc,hs,hp⟩
    have hC : U=restrictedSquareTailCandidate T := by
      rw [restrictedSquareTailCandidate,squarePrefixSigma_eq hT]
      exact (restricted_tail_gcd_identities hT hu hc hp hs).1
    unfold restrictedSquareCompletion
    dsimp only
    rw [←hC,ite_eq_left ⟨hu,hc,hs,(bal hu hc).mpr hp⟩]

/-- A rejected candidate rules out all restricted completions. -/
theorem restrictedSquareCompletion_eq_none_iff {T : ℕ} (hT : 0<T) :
    restrictedSquareCompletion T=none ↔ ¬∃ U : ℕ,
      0<U ∧ T.Coprime U ∧ RestrictedSquareTail U ∧ (T*U).Perfect := by
  simp only [←restrictedSquareCompletion_eq_some_iff hT]
  cases restrictedSquareCompletion T <;> simp

/-- Controls include the perfect product 28, an empty tail, a rejection,
and a restricted tail containing nine. -/
theorem restricted_square_controls :
    restrictedSquareCompletion 7=some 4 ∧ restrictedSquareCompletion 6=some 1 ∧
    restrictedSquareCompletion 2=none ∧ RestrictedSquareTail 225 ∧ squarePrefixSigma 225=403 := by
  decide +kernel

end OddPerfect.SquareTail
