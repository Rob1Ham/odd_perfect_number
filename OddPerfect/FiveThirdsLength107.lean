module

public import OddPerfect.FiveThirdsSupplierTargets
public import OddPerfect.FiveThirdsSevenSuppliers
public import OddPerfect.FiveThirdsFiftyTwo
import all OddPerfect.FiveThirdsFiftyTwo
import OddPerfect.LargeOrderPrime
import Mathlib.Tactic.NormNum.Prime

/-!
# The length-107 output at 61

BRANCH_MAP: A1. Closure: a length multiple of 107 forces the published
190-digit prime, distinct from every nonidentity supplier of 61. If its
length is divisible by five, its own fourth-power block forces two distinct
ordinary primes of the cofactor to odd multiplicity.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- The prime designated p190 in the base-61 minus row at length 107. -/
abbrev length107Output : ℕ :=
  1787068072183489959355917245074490852001974374710474511066168213268167897664877679792661268797505940832263998751724784843720723117733561936531170027436678181088514971669145376304688265206367

/-- A partial factorization of Q−1 suffices. Its known factors include the
previously certified large factor at length 53. -/
theorem length_one_hundred_seven_output_prime : Nat.Prime length107Output := by
  apply prime_of_largeOrderCheck (b := 1761992663761319958911374967338854442437476632237452724743014008744678273779231331030986733453883312505894278854468733390163956255759546523445673452586315741489770307551503625355686233532506)
    (factors := [(2,1),(31,1),(61,1),(107,1),(2333,1),(largeLength53Factor,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by decide,by norm_num,by norm_num,by norm_num,by norm_num,fifty_two_large_output_prime,by simp⟩
  · decide +kernel

/-- Every multiple of 107 in the exponent length forces the entire prime Q
into the cofactor, regardless of the number of other primes. -/
theorem length_one_hundred_seven_forces_prime {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (len : 107 ∣ v.factorization 61+1) :
    length107Output ∈ v.primeFactors := by
  have h61 := (FiveThirdsCofactor.cofactor_shape hv h).2.2.2
  have hp : Nat.Prime 61 := by decide
  have chain := (IndexComponent.sigma_dvd_of_length_dvd (e := 106) hp len).trans
    (component_divides hv (Nat.mem_primeFactors.mpr ⟨hp,h61,hv.ne'⟩))
  have sig : sigma 1 (61^106) = length107Output := by
    rw [sigma_one_apply_prime_pow hp]; decide +kernel
  rw [sig] at chain
  exact Nat.mem_primeFactors.mpr ⟨length_one_hundred_seven_output_prime,
    (show Nat.Coprime length107Output 65 by decide).dvd_of_dvd_mul_left
      (h ▸ dvd_mul_of_dvd_right chain 61),hv.ne'⟩

/-- On an eleven-prime witness the length-107 prime and the lifted supplier
must occur at different components. -/
theorem five_thirds_length_107_distinct_supplier {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d = 5*d) (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 11) (len : 107 ∣ d.factorization 61+1) :
    length107Output ∈ d.primeFactors ∧ ∃ p ∈ d.primeFactors, p ≠ length107Output ∧
      5 ∣ d.factorization p+1 ∧ 61^12 ∣ p^5-1 := by
  obtain ⟨v,decomp,hv,bal,_,same⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  obtain ⟨p,hp,hne,hlen,lift,_,_⟩ := five_thirds_order_five_supplier_of_card_le_eleven hd h hc small
  have out := length_one_hundred_seven_forces_prime hv bal (same ▸ len)
  refine ⟨Nat.mem_primeFactors.mpr ⟨length_one_hundred_seven_output_prime,
    decomp ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors out) _, hd.ne'⟩,p,hp,?_,hlen,lift⟩
  rintro rfl
  exact hne (by decide)

/-- If the length at the 190-digit prime is divisible by five, at least two
other ordinary components are 11 modulo 15. Both divide its fourth-power
divisor sum to odd multiplicity. -/
theorem length_one_hundred_seven_two_targets {v : ℕ} (hv : 0 < v)
    (h : 61 * sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (len : 107 ∣ v.factorization 61+1) (atQ : 5 ∣ v.factorization length107Output+1) :
    ∃ q r : ℕ, q ≠ r ∧
      (q ∈ v.primeFactors.erase length107Output ∧ q%15 = 11 ∧
        Odd ((sigma 1 (length107Output^4)).factorization q)) ∧
      (r ∈ v.primeFactors.erase length107Output ∧ r%15 = 11 ∧
        Odd ((sigma 1 (length107Output^4)).factorization r)) := by
  have Qprime := length_one_hundred_seven_output_prime
  have Qmem := length_one_hundred_seven_forces_prime hv h len
  obtain ⟨q,r,ne,hq,hr⟩ := cofactor_two_odd_fifth_targets hv h hs Qmem
    (by decide) atQ (Or.inr (Or.inl (by decide)))
  have no5 : ¬5 ∣ sigma 1 (length107Output^4) := by
    rw [sigma_one_apply_prime_pow Qprime]
    decide +kernel
  have target {z : ℕ} (hz : z.Prime ∧ z%3 = 2 ∧
      Odd ((sigma 1 (length107Output^4)).factorization z) ∧
      (z=5 ∨ z ∈ v.primeFactors.erase length107Output)) :
      z ∈ v.primeFactors.erase length107Output ∧ z%15 = 11 ∧
        Odd ((sigma 1 (length107Output^4)).factorization z) := by
    obtain ⟨pr,res,odd,mem⟩ := hz
    have oddmod := Nat.odd_iff.mp odd
    have dvd := Nat.dvd_of_factorization_pos (show (sigma 1 (length107Output^4)).factorization z ≠ 0 by omega)
    have ne5 : z ≠ 5 := by rintro rfl; exact no5 dvd
    have cls := (fifth_sigma_target_order Qprime pr ne5 dvd).2
    have size := pr.one_lt
    exact ⟨mem.resolve_left ne5,by omega,odd⟩
  exact ⟨q,r,ne,target hq,target hr⟩

end OddPerfect.FiveThirds
