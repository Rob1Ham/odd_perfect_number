module

public import OddPerfect.FiveThirdsTwelveCappedArithmetic
public import OddPerfect.FiveThirdsTwelveCappedCoprime
public import OddPerfect.FiveThirdsTwelveFixedHeight
public import OddPerfect.FiveThirdsTwelveDisjointOutputs
import all OddPerfect.FiveThirdsTwelveDisjointOutputs

/-!
# A thirteen-prime requirement in the two-residue five-thirds family

BRANCH_MAP: A1. Under the twelve-prime cap the lengths at 47, 2063 and
3329 belong to finite ranges. Every choice of a prime divisor of each
length forces five distinct outside primes into four positions.
-/

public section
namespace OddPerfect.FiveThirds.TwelveCapped
open ArithmeticFunction Finset
open TwelveDisjoint (fixed fixedProduct)
attribute [local irreducible] rows residual

private theorem member_of_actual_index {v p n : ℕ} (hv : 0 < v) (h : 61*sigma 1 v=65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (floor : ∀ q ∈ v.primeFactors, q ∉ fixed → 10^6 < q)
    (base : p ∈ [47,2063,3329]) (mp : p ∈ v.primeFactors)
    (prime : n.Prime) (bound : n ≤ cap p) (len : n ∣ v.factorization p+1) : n ∈ rows p := by
  rcases capped_cover base prime bound with row | ⟨d,large,cop,geo,small | ⟨pd,one⟩⟩
  · exact row
  · obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have dv := geo.trans (TwelveDisjoint.geom_divides hv h mp prime len)
    obtain ⟨qv,free⟩ := mem_sdiff.mp (TwelveDisjoint.outside_of_factor hv dv cop qp qd)
    exact False.elim (((Nat.le_of_dvd (by omega : 0 < d) qd).trans small).not_gt (floor q qv free))
  · have dv := geo.trans (TwelveDisjoint.geom_divides hv h mp prime len)
    obtain ⟨dv',free⟩ := mem_sdiff.mp (TwelveDisjoint.outside_of_factor hv dv cop pd dvd_rfl)
    exact False.elim (free ((hs d dv' one) ▸ (by decide : 61 ∈ fixed)))

/-- The five specified cofactor primes are incompatible with nine total primes. -/
theorem cofactor_fixed_five_excluded {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v=65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (small : v.primeFactors.card ≤ 9)
    (m41 : 41 ∈ v.primeFactors) (m47 : 47 ∈ v.primeFactors)
    (m2063 : 2063 ∈ v.primeFactors) (m3329 : 3329 ∈ v.primeFactors) : False := by
  have m61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩
  have members : fixed ⊆ v.primeFactors := by
    intro p pm
    simp only [fixed,mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl <;> assumption
  have floor := fun q qm away => TwelveFixedFloor.five_base_floor hv h hs m41 m47 m2063 m3329
    (q := q) qm away
  obtain ⟨_,b47,b2063,b3329⟩ := TwelveFixedHeight.five_base_lengths hv h small m41 m47 m2063 m3329
  have choose {p : ℕ} (base : p ∈ [47,2063,3329]) (mp : p ∈ v.primeFactors)
      (bound : v.factorization p+1 ≤ cap p) :
      ∃ n ∈ rows p, residual p n ∣ 65*v := by
    obtain ⟨q,pq,len⟩ := Nat.exists_prime_and_dvd (n := v.factorization p+1) (by
      have pos := (Nat.prime_of_mem_primeFactors mp).factorization_pos_of_dvd hv.ne'
        (Nat.dvd_of_mem_primeFactors mp)
      omega)
    have row := member_of_actual_index hv h hs floor base mp pq
      ((Nat.le_of_dvd (Nat.succ_pos _) len).trans bound) len
    exact ⟨q,row,(capped_good base row).2.2.1.trans (TwelveDisjoint.geom_divides hv h mp pq len)⟩
  obtain ⟨i,mi,di⟩ := choose (by decide : 47 ∈ [47,2063,3329]) m47 b47
  obtain ⟨j,mj,dj⟩ := choose (by decide : 2063 ∈ [47,2063,3329]) m2063 b2063
  obtain ⟨k,mk,dk⟩ := choose (by decide : 3329 ∈ [47,2063,3329]) m3329 b3329
  obtain ⟨_,ci,_,strongi⟩ := capped_good (by decide : 47 ∈ [47,2063,3329]) mi
  obtain ⟨_,cj,_,strongj⟩ := capped_good (by decide : 2063 ∈ [47,2063,3329]) mj
  obtain ⟨ak,ck,_,_⟩ := capped_good (by decide : 3329 ∈ [47,2063,3329]) mk
  obtain ⟨ri,ni⟩ := strongi (by decide)
  obtain ⟨rj,nj⟩ := strongj (by decide)
  exact TwelveDisjoint.cofactor_not_three_disjoint_outputs hv hs small members di dj dk ci cj ck
    ri rj ni nj ak
    (pair_coprime (by decide : (47,2063) ∈ [(47,2063),(47,3329),(2063,3329)]) mi mj)
    (pair_coprime (by decide : (47,3329) ∈ [(47,2063),(47,3329),(2063,3329)]) mi mk)
    (pair_coprime (by decide : (2063,3329) ∈ [(47,2063),(47,3329),(2063,3329)]) mj mk)

/-- Any two-residue five-thirds witness containing the four named ordinary
primes needs at least thirteen distinct prime divisors in the original number. -/
theorem five_thirds_thirteen_of_four_fixed_primes {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun q => q%3=1)).card ≤ 2)
    (h41 : 41 ∈ d.primeFactors) (h47 : 47 ∈ d.primeFactors) (h2063 : 2063 ∈ d.primeFactors) (h3329 : 3329 ∈ d.primeFactors) :
    13 ≤ (5*d).primeFactors.card := by
  by_contra failure
  have small : (5*d).primeFactors.card ≤ 12 := Nat.le_of_lt_succ (lt_of_not_ge failure)
  obtain ⟨v,decomp,hv,bal,hs,_⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have room := cofactor_support_card_add_three hv bal decomp
  have transfer {p : ℕ} (mem : p ∈ d.primeFactors) (away : ¬p ∣ 3^2*13^2) :
      p ∈ v.primeFactors := by
    rw [decomp,Nat.primeFactors_mul (by decide) hv.ne'] at mem
    exact (Finset.mem_union.mp mem).resolve_left (fun f => away (Nat.dvd_of_mem_primeFactors f))
  exact cofactor_fixed_five_excluded hv bal hs (by omega)
    (transfer h41 (by decide)) (transfer h47 (by decide))
    (transfer h2063 (by decide)) (transfer h3329 (by decide))

end OddPerfect.FiveThirds.TwelveCapped
