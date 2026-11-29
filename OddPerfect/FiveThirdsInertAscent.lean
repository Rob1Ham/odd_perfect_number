module

public import OddPerfect.GeometricSquareClass
public import OddPerfect.FiveThirdsSupplierChainShape
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.FieldTheory.Finite.Basic

/-!
# Increasing chains of inert primes in the supplier's geometric sums

BRANCH_MAP: ROOT. Closure argument: exclude the family with even multiplicity
at every inert prime of A=σ(3ᴱ) and an odd-multiplicity inert prime other than
5 in Φ₅(p), with both E and F unrestricted.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

/-- A number congruent to two modulo three has a prime of the same residue
occurring with odd multiplicity. -/
theorem exists_inert_odd_factor {n : ℕ} (hn : n%3=2) :
    ∃ s∈n.primeFactors, s%3=2 ∧ Odd (n.factorization s) := by
  by_contra none
  have one : n ≡ 1 [MOD 3] := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : n≠0)]
    apply Nat.ModEq.prod_one
    intro s hm
    have nz : ¬3∣s := fun h => (by omega : ¬3∣n) (h.trans (Nat.dvd_of_mem_primeFactors hm))
    rcases (by omega : s%3=1 ∨ s%3=2) with one | two
    · simpa using (show s ≡ 1 [MOD 3] from one).pow (n.factorization s)
    · have no : ¬Odd (n.factorization s) := fun odd => none ⟨s,hm,two,odd⟩
      have even : n.factorization s=2*(n.factorization s/2) := by rw [Nat.odd_iff] at no; omega
      have square : s^2 ≡ 1 [MOD 3] := ((show s ≡ 2 [MOD 3] from two).pow 2).trans (by decide)
      rw [even,pow_mul]
      simpa using square.pow _
  exact (by omega : n%3≠1) one

private theorem block_congr_length {p m : ℕ} (h : p≡1 [MOD m]) (d : ℕ) :
    geometricBlock p d ≡ d [MOD m] := by
  induction d with
  | zero => simp [geometricBlock,Nat.ModEq]
  | succ d ih =>
    rw [geometricBlock,sum_range_succ,← geometricBlock]
    simpa using ih.add (h.pow d)

/-- A prime in a prime-length block has order equal to that length whenever
it differs from the length, or when the base differs from one modulo the length. -/
theorem inert_block_order {p d s : ℕ} (hd : d.Prime) (hs : s.Prime)
    (hit : s∣geometricBlock p d) (exception : s≠d ∨ (p:ZMod d)≠1) :
    orderOf (p:ZMod s)=d ∧ d<s ∧ (p:ZMod s)≠1 := by
  let : Fact s.Prime := ⟨hs⟩
  have nz : (∑ i∈range d,(p:ZMod s)^i)=0 := by
    simpa [geometricBlock] using (ZMod.natCast_eq_zero_iff _ s).mpr hit
  have powone : (p:ZMod s)^d=1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,nz,zero_mul]
  have ne : (p:ZMod s)≠1 := by
    intro eq
    have ds : s∣d := (ZMod.natCast_eq_zero_iff d s).mp (by simpa [eq] using nz)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hd).mp ds
    exact exception.elim (fun h => h rfl) (fun h => h eq)
  let : Fact d.Prime := ⟨hd⟩
  have ord := orderOf_eq_prime powone ne
  have base : (p:ZMod s)≠0 := by
    intro h
    simp [h,zero_pow hd.ne_zero] at powone
  have card := ZMod.orderOf_dvd_card_sub_one base
  rw [ord] at card
  have bound := Nat.le_of_dvd (by have := hs.one_lt; omega : 0<s-1) card
  exact ⟨ord,by have := hs.one_lt; omega,ne⟩

/-- Every inert prime length with nontrivial base forces a larger inert prime
of odd multiplicity, whose multiplicative order recovers the preceding prime. -/
theorem inert_prime_successor {p r : ℕ} (pmod : p%3=1) (hr : r.Prime)
    (rmod : r%3=2) (hne : (p:ZMod r)≠1) :
    ∃ s : ℕ, s.Prime ∧ s%3=2 ∧ r<s ∧ orderOf (p:ZMod s)=r ∧
      (p:ZMod s)≠1 ∧ Odd ((geometricBlock p r).factorization s) := by
  have mod := block_congr_length (show p≡1 [MOD 3] from pmod) r
  obtain ⟨s,mem,res,odd⟩ := exists_inert_odd_factor (mod.trans (show r≡2 [MOD 3] from rmod))
  have prime := Nat.prime_of_mem_primeFactors mem
  obtain ⟨ord,lt,ne⟩ := inert_block_order hr prime (Nat.dvd_of_mem_primeFactors mem) (Or.inr hne)
  exact ⟨s,prime,res,lt,ord,ne,odd⟩

/-- Increasing paths in which a prime's multiplicative order recovers its predecessor. -/
inductive InertTrail (p q : ℕ) : ℕ → Prop
  | root : InertTrail p q q
  | step {x y : ℕ} : InertTrail p q x → x<y → orderOf (p:ZMod y)=x → InertTrail p q y

theorem InertTrail.le {p q t : ℕ} (path : InertTrail p q t) : q≤t := by
  induction path with
  | root => rfl
  | step _ lt _ ih => exact ih.trans lt.le

/-- Two fifth-block roots of different values cannot reach a common prime.
Every non-root vertex has a unique predecessor larger than five. -/
theorem InertTrail.unique_root {p q u t : ℕ} (qlo : 5<q) (ulo : 5<u)
    (oq : orderOf (p:ZMod q)=5) (ou : orderOf (p:ZMod u)=5)
    (path : InertTrail p q t) (other : InertTrail p u t) : q=u := by
  induction path with
  | root =>
    cases other with
    | root => rfl
    | step pre _ order => have := pre.le; omega
  | step pre _ order ih =>
    cases other with
    | root => have := pre.le; omega
    | step up _ uorder =>
      have eq := order.symm.trans uorder
      subst_vars
      exact ih up

/-- Among length divisors reachable from the initial prime, take the largest.
Its successor is an inert prime outside the length, reached along the same path. -/
theorem inert_ascent_exit {p L r : ℕ} (hL : 0<L) (pmod : p%3=1) (hr : r.Prime)
    (rmod : r%3=2) (hdiv : r∣L) (hne : (p:ZMod r)≠1) :
    ∃ d t : ℕ, r≤d ∧ d.Prime ∧ d%3=2 ∧ d∣L ∧ t.Prime ∧ t%3=2 ∧ d<t ∧
      orderOf (p:ZMod t)=d ∧ ¬t∣L ∧ Odd ((geometricBlock p d).factorization t) ∧
      InertTrail p r t := by
  classical
  let V := L.primeFactors.filter (fun x => x%3=2 ∧ (p:ZMod x)≠1 ∧ InertTrail p r x)
  have start : r∈V := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hdiv,hL.ne'⟩,rmod,hne,.root⟩
  have nonempty : V.Nonempty := ⟨r,start⟩
  let d := V.max' nonempty
  obtain ⟨dm,dmod,dne,path⟩ := mem_filter.mp (V.max'_mem nonempty)
  have dp := Nat.prime_of_mem_primeFactors dm
  obtain ⟨t,tp,tmod,lt,ord,tne,odd⟩ := inert_prime_successor pmod dp dmod dne
  have next : InertTrail p r t := .step path lt ord
  have out : ¬t∣L := by
    intro dv
    have tm : t∈V := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨tp,dv,hL.ne'⟩,tmod,tne,next⟩
    exact (not_lt_of_ge (V.le_max' _ tm)) lt
  exact ⟨d,t,path.le,dp,dmod,Nat.dvd_of_mem_primeFactors dm,tp,tmod,lt,ord,out,odd,next⟩

end OddPerfect.FiveThirds
