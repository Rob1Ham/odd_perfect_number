module

public import OddPerfect.FiveThirdsTwelveDisjointOutputsData
public import OddPerfect.FiveThirdsSevenSuppliers
public import OddPerfect.FiveThirdsTwelveFixedFloor
import all OddPerfect.FiveThirdsSupplierTargets
import all OddPerfect.FiveThirdsFiftyTwo

/-!
# Disjoint prime outputs at three bases in the twelve-prime branch

BRANCH_MAP: A1. Two nonsquare residuals congruent to one modulo three
require two distinct prime divisors each, and a third residual requires
one. Pairwise coprimality makes the five output primes distinct.
-/

public section
namespace OddPerfect.FiveThirds.TwelveDisjoint
open ArithmeticFunction Finset

private theorem two_le_prime_factors {a : ℕ} (mod3 : a%3=1) (ns : ¬IsSquare a)
    (residue : ∀ p, p.Prime → p ∣ a → p%3=2) : 2 ≤ a.primeFactors.card := by
  obtain ⟨p,q,ne,pp,op,pq,oq⟩ := two_odd_factors mod3 ns residue
  have mem {r} (prime : Nat.Prime r) (odd : Odd (a.factorization r)) : r ∈ a.primeFactors := by
    have dv : r ∣ a := by
      by_contra none
      rw [Nat.factorization_eq_zero_of_not_dvd none] at odd
      exact (by decide : ¬Odd 0) odd
    exact Nat.mem_primeFactors.mpr ⟨prime,dv,by omega⟩
  exact Finset.one_lt_card.mpr ⟨p,mem pp op,q,mem pq oq,ne⟩

/-- Five distinct output primes are necessary, independently of the
particular components supplying the three pairwise coprime divisors. -/
theorem five_outputs_of_coprime_residuals {a b c : ℕ} (ab : a.Coprime b)
    (ac : a.Coprime c) (bc : b.Coprime c) (apos : a%3=1) (bpos : b%3=1)
    (ans : ¬IsSquare a) (bns : ¬IsSquare b) (cpos : 1 < c)
    (ar : ∀ q, q.Prime → q ∣ a → q%3=2) (br : ∀ q, q.Prime → q ∣ b → q%3=2) :
    5 ≤ (a.primeFactors ∪ b.primeFactors ∪ c.primeFactors).card := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
  have cp : 0 < c.primeFactors.card := Finset.card_pos.mpr
    ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩⟩
  have aa := two_le_prime_factors apos ans ar
  have bb := two_le_prime_factors bpos bns br
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac.disjoint_primeFactors,bc.disjoint_primeFactors⟩),
    card_union_of_disjoint ab.disjoint_primeFactors]
  omega

private theorem fixed_dvd {q : ℕ} (mem : q ∈ fixed) : q ∣ fixedProduct := by
  simp only [fixed,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide

private theorem outside_of_factor {v r q : ℕ} (hv : 0 < v) (div : r ∣ 65*v)
    (cop : r.Coprime (65*fixedProduct)) (prime : q.Prime) (factor : q ∣ r) :
    q ∈ v.primeFactors \ fixed := by
  have non := prime.coprime_iff_not_dvd.mp (cop.coprime_dvd_left factor)
  have qv := (prime.dvd_mul.mp (factor.trans div)).resolve_left
    (fun h65 => non (dvd_mul_of_dvd_left h65 _))
  exact mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,qv,hv.ne'⟩,
    fun f => non (dvd_mul_of_dvd_right (fixed_dvd f) _)⟩

private theorem geom_divides {v p n : ℕ} (hv : 0 < v) (h : 61*sigma 1 v=65*v)
    (mp : p ∈ v.primeFactors) (prime : n.Prime) (len : n ∣ v.factorization p+1) :
    geom p n ∣ 65*v := by
  have short : geom p n = sigma 1 (p^(n-1)) := by
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors mp),Nat.sub_add_cancel prime.pos]
    rfl
  rw [short,←h]
  exact dvd_mul_of_dvd_right ((sigma_dvd_of_length_dvd (Nat.prime_of_mem_primeFactors mp)
    prime.pos len).trans (component_divides hv mp)) _

private theorem good_of_length {v p n : ℕ} (hv : 0 < v) (h : 61*sigma 1 v=65*v)
    (floor : ∀ q ∈ v.primeFactors, q ∉ fixed → 10^6 < q)
    (base : p ∈ [47,2063,3329]) (mp : p ∈ v.primeFactors)
    (prime : n.Prime) (cap : n ≤ 101) (len : n ∣ v.factorization p+1) : n ∈ good p := by
  rcases cover base prime cap with yes|badmem
  · exact yes
  · obtain ⟨⟨m,d⟩,mem,rfl⟩ := List.mem_map.mp badmem
    obtain ⟨big,small,cop,divide⟩ := bad_arithmetic base mem
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    obtain ⟨qv,free⟩ := mem_sdiff.mp
      (outside_of_factor hv (divide.trans (geom_divides hv h mp prime len)) cop qp qd)
    exact False.elim (((Nat.le_of_dvd (by omega : 0 < d) qd).trans small).not_gt (floor q qv free))

/-- Five mutually distinct outside factors exceed the four free cofactor positions. -/
theorem cofactor_not_three_disjoint_outputs {v a b c : ℕ} (hv : 0 < v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (small : v.primeFactors.card ≤ 9)
    (members : fixed ⊆ v.primeFactors) (di' : a ∣ 65*v) (dj' : b ∣ 65*v) (dk' : c ∣ 65*v)
    (ci : a.Coprime (65*fixedProduct)) (cj : b.Coprime (65*fixedProduct))
    (ck : c.Coprime (65*fixedProduct)) (ri : a%3=1) (rj : b%3=1)
    (ni : ¬IsSquare a) (nj : ¬IsSquare b) (ak : 1<c)
    (ab : a.Coprime b) (ac : a.Coprime c) (bc : b.Coprime c) : False := by
  have res {u : ℕ} (div : u ∣ 65*v) (cop : u.Coprime (65*fixedProduct)) (mod3 : u%3=1)
      {q : ℕ} (prime : q.Prime) (factor : q ∣ u) : q%3=2 := by
    obtain ⟨qv,free⟩ := mem_sdiff.mp (outside_of_factor hv div cop prime factor)
    have not1 : q%3 ≠ 1 := fun eq => free ((hs q qv eq) ▸ (by decide : 61 ∈ fixed))
    have not0 : ¬3 ∣ q := fun dv => (show ¬3 ∣ u by omega) (dv.trans factor)
    omega
  have card := five_outputs_of_coprime_residuals ab ac bc ri rj ni nj ak
    (fun _ qp dv => res di' ci ri qp dv) (fun _ qp dv => res dj' cj rj qp dv)
  have range {u : ℕ} (div : u ∣ 65*v) (cop : u.Coprime (65*fixedProduct)) :
      u.primeFactors ⊆ v.primeFactors \ fixed := fun q qm =>
    outside_of_factor hv div cop (Nat.prime_of_mem_primeFactors qm) (Nat.dvd_of_mem_primeFactors qm)
  have cap := card.trans (card_le_card (union_subset (union_subset (range di' ci) (range dj' cj)) (range dk' ck)))
  rw [card_sdiff_of_subset members,show fixed.card=5 by decide] at cap
  omega

/-- No cofactor with the specified five bases and at most nine primes
can have a prime length divisor through 101 at all three selected bases. -/
theorem cofactor_small_indices_excluded_of_floor {v i j k : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v=65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (small : v.primeFactors.card ≤ 9) (members : fixed ⊆ v.primeFactors)
    (floor : ∀ q ∈ v.primeFactors, q ∉ fixed → 10^6 < q)
    (ip : i.Prime) (jp : j.Prime) (kp : k.Prime) (ic : i ≤ 101) (jc : j ≤ 101) (kc : k ≤ 101)
    (il : i ∣ v.factorization 47+1) (jl : j ∣ v.factorization 2063+1)
    (kl : k ∣ v.factorization 3329+1) : False := by
  have m47 := members (by decide : 47 ∈ fixed)
  have m2063 := members (by decide : 2063 ∈ fixed)
  have m3329 := members (by decide : 3329 ∈ fixed)
  have gi := good_of_length hv h floor (by decide : 47 ∈ [47,2063,3329]) m47 ip ic il
  have gj := good_of_length hv h floor (by decide : 2063 ∈ [47,2063,3329]) m2063 jp jc jl
  have gk := good_of_length hv h floor (by decide : 3329 ∈ [47,2063,3329]) m3329 kp kc kl
  obtain ⟨ai,ci,di,ri,ni⟩ := good_arithmetic (by decide : 47 ∈ [47,2063,3329]) gi
  obtain ⟨aj,cj,dj,rj,nj⟩ := good_arithmetic (by decide : 2063 ∈ [47,2063,3329]) gj
  obtain ⟨ak,ck,dk,_,_⟩ := good_arithmetic (by decide : 3329 ∈ [47,2063,3329]) gk
  have ns {u : ℕ} (check : u.sqrt*u.sqrt ≠ u) : ¬IsSquare u := by
    rintro ⟨s,rfl⟩
    exact check (by simp)
  have di' := di.trans (geom_divides hv h m47 ip il)
  have dj' := dj.trans (geom_divides hv h m2063 jp jl)
  have dk' := dk.trans (geom_divides hv h m3329 kp kl)
  exact cofactor_not_three_disjoint_outputs hv hs small members di' dj' dk' ci cj ck
    ri rj (ns ni) (ns nj) ak
    (pair_coprime (by decide : (47,2063) ∈ [(47,2063),(47,3329),(2063,3329)]) gi gj)
    (pair_coprime (by decide : (47,3329) ∈ [(47,2063),(47,3329),(2063,3329)]) gi gk)
    (pair_coprime (by decide : (2063,3329) ∈ [(47,2063),(47,3329),(2063,3329)]) gj gk)

/-- At the original 5/3 witness, one of any three prime index divisors at
47, 2063 and 3329 exceeds 101. The fifth fixed base forces the prime floor
by abundance, with no minimum assumption on the other prime divisors. -/
theorem five_thirds_one_of_three_indices_gt_101 {d i j k : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d=5*d) (hc : (d.primeFactors.filter (fun q => q%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 12)
    (h41 : 41 ∈ d.primeFactors) (h47 : 47 ∈ d.primeFactors)
    (h2063 : 2063 ∈ d.primeFactors) (h3329 : 3329 ∈ d.primeFactors)
    (ip : i.Prime) (jp : j.Prime) (kp : k.Prime) (il : i ∣ d.factorization 47+1)
    (jl : j ∣ d.factorization 2063+1) (kl : k ∣ d.factorization 3329+1) :
    101 < i ∨ 101 < j ∨ 101 < k := by
  by_contra! bounds
  obtain ⟨v,decomp,hv,bal,hs,_⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have room := cofactor_support_card_add_three hv bal decomp
  have transfer {p} (mem : p ∈ d.primeFactors) (away : ¬p ∣ 3^2*13^2) :
      p ∈ v.primeFactors ∧ d.factorization p = v.factorization p := by
    rw [decomp,Nat.primeFactors_mul (by decide) hv.ne',mem_union] at mem
    refine ⟨mem.resolve_left (fun fixed => away (Nat.dvd_of_mem_primeFactors fixed)),?_⟩
    rw [decomp,Nat.factorization_mul (by decide) hv.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd away,zero_add]
  obtain ⟨m41,_⟩ := transfer h41 (by decide)
  obtain ⟨m47,e47⟩ := transfer h47 (by decide)
  obtain ⟨m2063,e2063⟩ := transfer h2063 (by decide)
  obtain ⟨m3329,e3329⟩ := transfer h3329 (by decide)
  have m61 : 61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv bal).2.2.2,hv.ne'⟩
  have sub : fixed ⊆ v.primeFactors := by
    intro p pm
    simp only [fixed,mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl <;> assumption
  rw [e47] at il
  rw [e2063] at jl
  rw [e3329] at kl
  exact cofactor_small_indices_excluded_of_floor hv bal hs (by omega) sub
    (fun q qm away => TwelveFixedFloor.five_base_floor hv bal hs m41 m47 m2063 m3329 qm away)
    ip jp kp bounds.1 bounds.2.1 bounds.2.2 il jl kl

/-- In particular one entire exponent length has no prime divisor through 101. -/
theorem five_thirds_one_of_three_least_prime_indices_gt_101 {d : ℕ} (hd : 0 < d)
    (h : 3*sigma 1 d=5*d) (hc : (d.primeFactors.filter (fun q => q%3=1)).card ≤ 2)
    (small : (5*d).primeFactors.card ≤ 12)
    (h41 : 41 ∈ d.primeFactors) (h47 : 47 ∈ d.primeFactors)
    (h2063 : 2063 ∈ d.primeFactors) (h3329 : 3329 ∈ d.primeFactors) :
    101 < (d.factorization 47+1).minFac ∨ 101 < (d.factorization 2063+1).minFac ∨
      101 < (d.factorization 3329+1).minFac := by
  have prime {p : ℕ} (mp : p ∈ d.primeFactors) : (d.factorization p+1).minFac.Prime := by
    have pos := (Nat.prime_of_mem_primeFactors mp).factorization_pos_of_dvd hd.ne'
      (Nat.dvd_of_mem_primeFactors mp)
    exact Nat.minFac_prime (by omega)
  exact five_thirds_one_of_three_indices_gt_101 hd h hc small h41 h47 h2063 h3329
    (prime h47) (prime h2063) (prime h3329) (Nat.minFac_dvd _) (Nat.minFac_dvd _) (Nat.minFac_dvd _)

end OddPerfect.FiveThirds.TwelveDisjoint
