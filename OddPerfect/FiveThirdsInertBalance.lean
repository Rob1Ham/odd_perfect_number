module

public import OddPerfect.FiveThirdsSupplierChainShape
public import OddPerfect.FiveThirdsElevenJointSupply
import all OddPerfect.FiveThirdsSixtyOneFourLarge
import Mathlib.NumberTheory.Multiplicity

/-!
# Inert prime valuations in the two high components

BRANCH_MAP: ROOT. Exclude the family with even multiplicity at every inert
prime of the component at 3 and an odd-multiplicity inert prime other than 5
in the fifth block of the supplier, for arbitrary high exponents. This file
accounts for all incoming factors at an inert prime and proves the length
divisibility step for each successive block.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

/-- All incoming valuation at an inert prime above 5 dividing the high
supplier's divisor sum comes from the two high components. Their exponents
at that prime sum to exactly two. -/
theorem FiveThirdsSupplierChain.inert_component_balance {N p s : ℕ}
    (c : FiveThirdsSupplierChain N p) (hs : s.Prime) (hlo : 5<s) (hin : s%3=2)
    (hdiv : s∣sigma 1 (p^N.factorization p)) :
    (sigma 1 (3^N.factorization 3)).factorization s +
      (sigma 1 (p^N.factorization p)).factorization s=2 := by
  have h15 := c.p15
  have p3 : p≠3 := by omega
  have sm := target c.perfect c.pPrime rfl hs (hs.odd_of_ne_two (by omega))
    (by rwa [←sigma_one_apply_prime_pow c.pPrime])
  have sq := c.square (Nat.dvd_of_mem_primeFactors sm) hs (by omega) (by omega) (by omega)
  have m3 : 3∈N.primeFactors := Finsupp.mem_support_iff.mpr (show N.factorization 3≠0 by have := c.three; omega)
  have mp : p∈N.primeFactors := Finsupp.mem_support_iff.mpr (show N.factorization p≠0 by have := c.pLen; omega)
  let w (q : ℕ) := (sigma 1 (q^N.factorization q)).factorization s
  have subset : ({3,p} : Finset ℕ) ⊆ N.primeFactors := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro m3 mp
  have reduced : (∑q∈({3,p}:Finset ℕ), w q) = ∑q∈N.primeFactors, w q := by
    apply sum_subset subset
    intro q qm hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    have qp := Nat.prime_of_mem_primeFactors qm
    by_cases five : q=5
    · subst q
      have val : sigma 1 5=6 := by decide
      have sev := hs.odd_of_ne_two (by omega)
      dsimp [w]
      rw [c.five,pow_one,val]
      exact Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    · dsimp [w]
      rw [c.square (Nat.dvd_of_mem_primeFactors qm) qp hn.1 five hn.2]
      exact Nat.factorization_eq_zero_of_not_dvd (two_mod_three_not_dvd_square_sigma hs hin qp)
  have perf : sigma 1 N=2*N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul c.perfect.2).mp c.perfect
  have v := congrArg (fun a : ℕ => a.factorization s) perf
  change (sigma 1 N).factorization s=(2*N).factorization s at v
  rw [isMultiplicative_sigma.multiplicative_factorization _ c.perfect.2.ne'] at v
  change (∏ q∈N.primeFactors,sigma 1 (q^N.factorization q)).factorization s=_ at v
  rw [Nat.factorization_prod_apply (fun q hq => (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)).ne'),
    Nat.factorization_mul (by decide) c.perfect.2.ne',Finsupp.add_apply,sq,
    Nat.factorization_eq_zero_of_lt (by omega : 2<s),zero_add] at v
  change ∑q∈N.primeFactors,w q=2 at v
  rw [←reduced] at v
  simpa [w,p3.symm] using v

private theorem block_product (p d k : ℕ) :
    (∑i∈range (d*k),p^i)=(∑i∈range d,p^i)*(∑i∈range k,(p^d)^i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp_rw [pow_add,pow_mul,←mul_sum]
    ring

private theorem block_pos (p : ℕ) {d : ℕ} (hd : 0<d) : 0<∑i∈range d,p^i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [geom_sum_succ]
  omega

private theorem odd_val_dvd {n s : ℕ} (ho : Odd (n.factorization s)) : s∣n := by
  by_contra hn
  rw [Nat.factorization_eq_zero_of_not_dvd hn] at ho
  exact (by decide : ¬Odd (0:ℕ)) ho

/-- An output of the short block gives a unit in the remaining geometric
factor whenever the output prime does not divide the full length. -/
private theorem unchanged_block {p F d s : ℕ} (hp : p.Prime) (hd : d∣F+1)
    (hdvd : s∣∑i∈range d,p^i) (hnot : ¬s∣F+1) :
    (sigma 1 (p^F)).factorization s=(∑i∈range d,p^i).factorization s := by
  have dpos := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos F)
  obtain ⟨k,hk⟩ := hd
  have kpos : 0<k := by by_contra! h; simp [show k=0 by omega] at hk
  have hpow : (p:ZMod s)^d=1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    apply sub_eq_zero.mp
    rw [←geom_sum_mul,hz,zero_mul]
  have qmod : ((∑i∈range k,(p^d)^i : ℕ) : ZMod s)=k := by simp [hpow]
  have nq : ¬s∣∑i∈range k,(p^d)^i := by
    intro h
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [qmod] at zero
    exact hnot (hk ▸ dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff _ _).mp zero) d)
  rw [sigma_one_apply_prime_pow hp,hk,block_product,Nat.factorization_mul
    (block_pos p dpos).ne' (block_pos (p^d) kpos).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nq,add_zero]

private theorem block_supplies {p F d s : ℕ} (hp : p.Prime) (hd : d∣F+1)
    (hodd : Odd ((∑i∈range d,p^i).factorization s)) : s∣sigma 1 (p^F) := by
  obtain ⟨k,hk⟩ := hd
  rw [sigma_one_apply_prime_pow hp,hk,block_product]
  exact dvd_mul_of_dvd_left (odd_val_dvd hodd) _

/-- Odd multiplicity in a block and even multiplicity in the component at 3
force the inert output prime to divide the full length at the supplier. -/
theorem FiveThirdsSupplierChain.inert_block_dvd_length {N p s d : ℕ}
    (c : FiveThirdsSupplierChain N p) (hs : s.Prime) (hlo : 5<s) (hin : s%3=2)
    (hd : d∣N.factorization p+1) (hodd : Odd ((∑j∈range d,p^j).factorization s))
    (hA : Even ((sigma 1 (3^N.factorization 3)).factorization s)) : s∣N.factorization p+1 := by
  by_contra hn
  have bal := c.inert_component_balance hs hlo hin (block_supplies c.pPrime hd hodd)
  rw [unchanged_block c.pPrime hd (odd_val_dvd hodd) hn] at bal
  have := Nat.odd_iff.mp hodd
  have := Nat.even_iff.mp hA
  omega

/-- If the chain stops at this output, the component at 3 supplies exactly
one factor and the exponent length supplies none. -/
theorem FiveThirdsSupplierChain.inert_block_terminal {N p s d : ℕ}
    (c : FiveThirdsSupplierChain N p) (hs : s.Prime) (hlo : 5<s) (hin : s%3=2)
    (hd : d∣N.factorization p+1) (hodd : Odd ((∑j∈range d,p^j).factorization s))
    (hnot : ¬s∣N.factorization p+1) :
    (sigma 1 (3^N.factorization 3)).factorization s=1 ∧ (N.factorization p+1).factorization s=0 := by
  have bal := c.inert_component_balance hs hlo hin (block_supplies c.pPrime hd hodd)
  rw [unchanged_block c.pPrime hd (odd_val_dvd hodd) hnot] at bal
  have := Nat.odd_iff.mp hodd
  exact ⟨by omega,Nat.factorization_eq_zero_of_not_dvd hnot⟩

/-- At an odd prime dividing the predecessor of an arbitrary base, the
geometric sum has the valuation of its length. The base may be composite. -/
private theorem geom_valuation_of_dvd_pred {s z k : ℕ} (hs : s.Prime) (ho : Odd s)
    (hz : 1<z) (hroot : s∣z-1) (hk : 0<k) :
    (∑i∈range k,z^i).factorization s=k.factorization s := by
  let _ : Fact s.Prime := ⟨hs⟩
  have hn : ¬s∣z := by
    intro h
    have h1 := Nat.dvd_sub h hroot
    rw [show z-(z-1)=1 by omega] at h1
    exact hs.not_dvd_one h1
  have v := Nat.multiplicity_pow_sub_pow ho hz hroot hn (n:=k) hk.ne'
  simp only [one_pow,Nat.multiplicity_eq_factorization hs] at v
  rw [←geom_sum_mul_of_one_le hz.le,Nat.factorization_mul (block_pos z hk).ne'
    (by omega),Finsupp.add_apply] at v
  omega

/-- On a prime-to-length block edge, exactly one factor of the output
prime occurs in the short block. Its remaining unit of total valuation is
shared between the component at 3 and the full supplier length. -/
theorem FiveThirdsSupplierChain.inert_block_edge_identity {N p s d : ℕ}
    (c : FiveThirdsSupplierChain N p) (hs : s.Prime) (hlo : 5<s) (hin : s%3=2)
    (hd : d∣N.factorization p+1) (hodd : Odd ((∑j∈range d,p^j).factorization s))
    (hsd : ¬s∣d) :
    (∑j∈range d,p^j).factorization s=1 ∧
      (sigma 1 (3^N.factorization 3)).factorization s+(N.factorization p+1).factorization s=1 := by
  have bal := c.inert_component_balance hs hlo hin (block_supplies c.pPrime hd hodd)
  have hdpos := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
  have hroot : s∣p^d-1 := by
    rw [←geom_sum_mul_of_one_le c.pPrime.one_lt.le]
    exact dvd_mul_of_dvd_left (odd_val_dvd hodd) _
  obtain ⟨k,hk⟩ := hd
  have kpos : 0<k := by by_contra! h; simp [show k=0 by omega] at hk
  have rem := geom_valuation_of_dvd_pred hs (hs.odd_of_ne_two (by omega))
    (one_lt_pow₀ c.pPrime.one_lt hdpos.ne') hroot kpos
  rw [sigma_one_apply_prime_pow c.pPrime,hk,block_product,Nat.factorization_mul
    (block_pos p hdpos).ne' (block_pos (p^d) kpos).ne',Finsupp.add_apply,rem] at bal
  rw [hk,Nat.factorization_mul hdpos.ne' kpos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hsd,zero_add]
  have := Nat.odd_iff.mp hodd
  omega

/-- When the supplier is one modulo an inert length prime and the component
at 3 supplies an even valuation, the full length supplies exactly two
copies of that prime. -/
theorem FiveThirdsSupplierChain.inert_length_square_of_dvd_pred {N p s : ℕ}
    (c : FiveThirdsSupplierChain N p) (hs : s.Prime) (hlo : 5<s) (hin : s%3=2)
    (hpred : s∣p-1) (hlen : s∣N.factorization p+1)
    (hA : Even ((sigma 1 (3^N.factorization 3)).factorization s)) :
    (sigma 1 (3^N.factorization 3)).factorization s=0 ∧ (N.factorization p+1).factorization s=2 := by
  have val : (sigma 1 (p^N.factorization p)).factorization s=(N.factorization p+1).factorization s := by
    rw [sigma_one_apply_prime_pow c.pPrime]
    exact geom_valuation_of_dvd_pred hs (hs.odd_of_ne_two (by omega)) c.pPrime.one_lt hpred (Nat.succ_pos _)
  have pos : 0<(N.factorization p+1).factorization s := hs.factorization_pos_of_dvd (by omega) hlen
  have supply : s∣sigma 1 (p^N.factorization p) := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at val
    omega
  have bal := c.inert_component_balance hs hlo hin supply
  rw [val] at bal
  have := Nat.even_iff.mp hA
  omega

end OddPerfect.FiveThirds
