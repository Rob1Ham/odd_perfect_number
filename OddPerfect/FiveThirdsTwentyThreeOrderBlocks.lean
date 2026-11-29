module

public import OddPerfect.FiveThirdsTwentyThreeExponent
public import OddPerfect.CyclotomicOrders
import all OddPerfect.FiveThirdsOrderBlocks
import OddPerfect.FiveThirdsInertAscent
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import OddPerfect.OddGeometricSquares
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Distinct cofactor primes for divisors of the length at 23

BRANCH_MAP: A1. A prime-power length divisor needs two cofactor primes of
its exact order. Counting these in addition to one prime for each other
nonunit order excludes length shapes whenever the available support is smaller.
-/

public section
namespace OddPerfect.FiveThirds.TwentyThreeOrders
open Finset ArithmeticFunction Polynomial

theorem two_of_power {v l : ℕ} (hv : 0<v) (h : 61*sigma 1 v=65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (m23 : 23 ∈ v.primeFactors)
    (prime : l.Prime) (floor : 31 ≤ l) (k : ℕ) (length : l^(k+1) ∣ v.factorization 23+1) :
    ∃ q ∈ v.primeFactors, ∃ r ∈ v.primeFactors, q ≠ r ∧ q ≠ 61 ∧ r ≠ 61 ∧
      orderOf (23 : ZMod q)=l^(k+1) ∧ orderOf (23 : ZMod r)=l^(k+1) := by
  let : Fact l.Prime := ⟨prime⟩
  let b := 23^(l^k)
  have odd := prime.odd_of_ne_two (by omega)
  have above : 31 ≤ l^(k+1) := floor.trans (Nat.le_self_pow (by omega) _)
  have base : 23 ≤ b := Nat.le_self_pow (pow_ne_zero _ prime.ne_zero) _
  have hb : block 23 (l^(k+1)) = geometricBlock b l := by
    have eq : (cyclotomic (l^(k+1)) ℤ).eval (23:ℤ) = (geometricBlock b l : ℕ) := by
      rw [cyclotomic_prime_pow_eq_geom_sum prime]
      simp [b, geometricBlock, eval_finsetSum]
    unfold block
    push_cast
    rw [eq,Int.natAbs_natCast]
  have divides := block_dvd_sigma hv.ne' m23 (by omega : 1<l^(k+1)) length
  rw [hb] at divides
  have exceptional : (b : ZMod l) ≠ 1 := by
    have away : (23 : ZMod l) ≠ 1 := by
      intro eq
      have cast : ((23:ℕ):ZMod l) = ((1:ℕ):ZMod l) := by simpa only [Nat.cast_ofNat, Nat.cast_one] using eq
      have := (ZMod.natCast_eq_natCast_iff' 23 1 l).mp cast
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      contradiction
    simpa [b,ZMod.pow_card_pow] using away
  have info (q : ℕ) (hq : q.Prime) (hit : q ∣ geometricBlock b l) :
      q ∈ v.primeFactors ∧ q ≠ 61 ∧ orderOf (23 : ZMod q)=l^(k+1) ∧ q%3=2 := by
    let : Fact q.Prime := ⟨hq⟩
    have ⟨ord,gap,ne⟩ := inert_block_order prime hq hit (Or.inr exceptional)
    have small : (23 : ZMod q)^(l^k) ≠ 1 := by simpa [b] using ne
    have big : (23 : ZMod q)^(l^(k+1))=1 := by
      rw [pow_succ l k,pow_mul]
      have lift := pow_orderOf_eq_one (b : ZMod q)
      rw [ord] at lift
      simpa only [b, Nat.cast_pow, Nat.cast_ofNat] using lift
    have full := orderOf_eq_prime_pow small big
    have n5 : q ≠ 5 := by omega
    have n13 : q ≠ 13 := by omega
    have n61 : q ≠ 61 := by
      have nz : (23 : ZMod q) ≠ 0 := by
        intro z
        rw [z, zero_pow (by omega : l^(k+1) ≠ 0)] at big
        exact zero_ne_one big
      have divisor := ZMod.orderOf_dvd_card_sub_one nz
      rw [full] at divisor
      have ld := (dvd_pow_self l (Nat.succ_ne_zero k)).trans divisor
      intro eq
      rw [eq] at ld
      have mem : l ∈ (60:ℕ).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨prime,ld,by decide⟩
      have catalog : (60:ℕ).primeFactors = {2,3,5} := by decide +kernel
      rw [catalog] at mem
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      omega
    have cop : ¬q ∣ 65 := by
      rw [show 65=5*13 by decide, hq.dvd_mul]
      simpa [Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5),
        Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13)] using And.intro n5 n13
    have qv := (hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right (hit.trans divides) 61)).resolve_left cop
    have mem := Nat.mem_primeFactors.mpr ⟨hq,qv,hv.ne'⟩
    have mod3 := (FortyOneThreeLarge.basic_residues hv h hs mem n61).1
    exact ⟨mem,n61,full,by omega⟩
  have mod3 : geometricBlock b l % 3 = 1 := by
    apply (ZMod.natCast_eq_natCast_iff' _ 1 3).mp
    have bz : (b : ZMod 3) = -1 := by
      dsimp [b]; push_cast
      rw [show (23 : ZMod 3) = -1 by decide, (odd.pow).neg_one_pow]
    simp [geometricBlock, bz, neg_one_geom_sum, Nat.not_even_iff_odd.mpr odd]
  have nonsq : ¬ IsSquare (geometricBlock b l) := by
    rw [geometricBlock_isSquare_iff_of_odd_length (by omega) prime.one_lt odd]
    omega
  obtain ⟨q,r,qp,qd,rp,rd,ne⟩ := two_primes_of_block mod3 nonsq (fun q pq hit => (info q pq hit).2.2.2)
  obtain ⟨mq,nq,oq,_⟩ := info q qp qd
  obtain ⟨mr,nr,orr,_⟩ := info r rp rd
  exact ⟨q,mq,r,mr,ne,nq,nr,oq,orr⟩

end OddPerfect.FiveThirds.TwentyThreeOrders
