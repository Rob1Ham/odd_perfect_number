module

public import OddPerfect.FiveThirdsTwoHighRemaining
public import OddPerfect.FiveThirdsSupplierTargets
import all OddPerfect.FiveThirdsSixtyOneFourthLengthThree
import all OddPerfect.FiveThirdsSixtyOneFourLarge
import all OddPerfect.FiveThirdsOneSixtyFive

/-!
# Divisor-sum chains forced by the actual supplier of five

Exclude actual five-thirds candidates with at most two fourth powers when
either 13 or 61 divides them, or when the supplier's fifth block forces a
forbidden square-prime chain.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

/-- The actual supplier and complete list of high primes after imposing
the two-fourth-powers upper bound. -/
structure FiveThirdsSupplierChain (N p : ℕ) : Prop where
  odd : Odd N
  perfect : N.Perfect
  five : N.factorization 5=1
  three : 4≤N.factorization 3
  no7 : ¬7∣N
  no11 : ¬11∣N
  pPrime : p.Prime
  p15 : p%15=1
  pLen : 5∣N.factorization p+1
  highs : (N.primeFactors.filter fun q => 4≤N.factorization q)={3,p}

theorem exists_five_thirds_supplier_chain {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (cap : (N.primeFactors.filter fun q => 4≤N.factorization q).card≤2) :
    ∃ p, FiveThirdsSupplierChain N p := by
  obtain ⟨h3,no11,_,p,pm,p15,len,_,high⟩ := five_thirds_two_high_remaining ho hN h5 cap
  have no7 : ¬7∣N := fun h => no_seven hN (by omega) h5.ge
    (at_least_two ho hN (by decide : Nat.Prime 7) (by decide) h)
  exact ⟨p,ho,hN,h5,h3,no7,no11,Nat.prime_of_mem_primeFactors pm,p15,len,high⟩

/-- Every prime divisor other than the Euler prime and the two high primes
occurs to exponent exactly two. -/
theorem FiveThirdsSupplierChain.square {N p q : ℕ} (s : FiveThirdsSupplierChain N p) (qd : q∣N)
    (qp : q.Prime) (q3 : q≠3) (q5 : q≠5) (qne : q≠p) : N.factorization q=2 := by
  have pm := Nat.mem_primeFactors.mpr ⟨qp,qd,s.perfect.2.ne'⟩
  have pos := qp.factorization_pos_of_dvd s.perfect.2.ne' qd
  have even := Nat.even_iff.mp (even_away_five s.odd s.perfect s.five q5)
  have notHigh : ¬4≤N.factorization q := by
    intro h
    have m : q∈(N.primeFactors.filter fun t => 4≤N.factorization t) := mem_filter.mpr ⟨pm,h⟩
    rw [s.highs] at m
    simp [q3,qne] at m
  omega

private theorem fifth_facts {N p q : ℕ} (s : FiveThirdsSupplierChain N p) (qp : q.Prime)
    (q5 : q≠5) (hd : q∣p^4+p^3+p^2+p+1) : q∣N ∧ q%5=1 ∧ q≠p := by
  have hd' : q∣sigma 1 (p^4) := by
    rw [sigma_one_apply_prime_pow s.pPrime]
    simpa [sum_range_succ,add_comm,add_assoc,add_left_comm] using hd
  obtain ⟨_,order⟩ := fifth_sigma_target_order s.pPrime qp q5 hd'
  have res : q%5=1 := by have := qp.one_lt; omega
  have qm := length_target (k:=4) s.perfect s.pPrime qp (qp.odd_of_ne_two (by omega))
    (by rwa [←sigma_one_apply_prime_pow s.pPrime]) s.pLen
  refine ⟨Nat.dvd_of_mem_primeFactors qm,res,?_⟩
  rintro rfl
  rw [sigma_one_apply_prime_pow s.pPrime,geom_sum_succ] at hd'
  exact s.pPrime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hd')

/-- A prime output from the fifth block other than 5 itself occurs in N. -/
theorem FiveThirdsSupplierChain.start {N p : ℕ} (s : FiveThirdsSupplierChain N p) :
    ∀ q : ℕ, q.Prime → q≠5 → q∣p^4+p^3+p^2+p+1 → q∣N :=
  fun _ qp ne hd => (fifth_facts s qp ne hd).1

/-- The same first output necessarily occurs squared. -/
theorem FiveThirdsSupplierChain.first_square {N p q : ℕ} (s : FiveThirdsSupplierChain N p)
    (qp : q.Prime) (q5 : q≠5) (hd : q∣p^4+p^3+p^2+p+1) : N.factorization q=2 := by
  obtain ⟨qm,mod5,ne⟩ := fifth_facts s qp q5 hd
  exact s.square qm qp (by omega) q5 ne

/-- Intermediate steps may only use a square source away from 3, 5 and p. -/
theorem FiveThirdsSupplierChain.step {N p : ℕ} (s : FiveThirdsSupplierChain N p) :
    ∀ q : ℕ, q∣N → q.Prime → q≠3 → q≠5 → q≠p →
      ∀ r : ℕ, r.Prime → 7≤r → r∣q^2+q+1 → r∣N := by
  intro q qd qp q3 q5 qne r rp rf hd
  apply Nat.dvd_of_mem_primeFactors (target s.perfect qp (s.square qd qp q3 q5 qne) rp (rp.odd_of_ne_two (by omega)) ?_)
  simpa [sum_range_succ,add_comm,add_assoc,add_left_comm] using hd

/-- Any prime equal to 11 or 16 modulo 35 would force the forbidden factor 7. -/
theorem FiveThirdsSupplierChain.fifth_avoids_residues {N p q : ℕ} (s : FiveThirdsSupplierChain N p)
    (qp : q.Prime) (res : q%35=11 ∨ q%35=16) : ¬q∣p^4+p^3+p^2+p+1 := by
  intro hd
  have q5 : q≠5 := by omega
  obtain ⟨qm,qmod,ne⟩ := fifth_facts s qp q5 hd
  apply s.no7 (s.step q qm qp (by omega) q5 ne 7 (by decide) le_rfl ?_)
  have red {t : ℕ} (rr : q ≡ t [MOD 7]) (ht : 7∣t^2+t+1) : 7∣q^2+q+1 :=
    ((((rr.pow 2).add rr).add (Nat.ModEq.refl (n:=7) 1)).dvd_iff (dvd_refl 7)).mpr ht
  rcases res with h|h
  · exact red (t:=4) (by change q%7=4; omega) (by decide)
  · exact red (t:=2) (by change q%7=2; omega) (by decide)

/-- At supplier 61 the forced square chain is 21491, 1097113, 37, and 7. -/
theorem FiveThirdsSupplierChain.supplier_ne_sixty_one {N p : ℕ} (s : FiveThirdsSupplierChain N p) : p≠61 := by
  rintro rfl
  have first := s.start 21491 p21491 (by decide) (by decide +kernel)
  have next := s.step 21491 first p21491 (by decide) (by decide) (by decide)
    1097113 p1097113 (by decide) (by decide +kernel)
  have last := s.step 1097113 next p1097113 (by decide) (by decide) (by decide)
    37 (by decide) (by decide) (by decide +kernel)
  exact s.no7 (s.step 37 last (by decide) (by decide) (by decide) (by decide) 7 (by decide) le_rfl (by decide))

set_option maxHeartbeats 1200000 in
private theorem no_sixty_one_component {N p : ℕ} (s : FiveThirdsSupplierChain N p) (hd : 61∣N) : False := by
  have p15 := s.p15
  have ne61 := s.supplier_ne_sixty_one.symm
  have q97 : Nat.Prime 97 := by decide
  have q3169 : Nat.Prime 3169 := by norm_num
  have d13 := s.step 61 hd p61 (by decide) (by decide) ne61 13 (by decide) (by decide) (by decide)
  have d97 := s.step 61 hd p61 (by decide) (by decide) ne61 97 q97 (by decide) (by decide)
  have d3169 := s.step 97 d97 q97 (by decide) (by decide) (by omega) 3169 q3169 (by decide) (by decide)
  have e13 := s.square d13 (by decide) (by decide) (by decide) (by omega)
  have e61 := s.square hd p61 (by decide) (by decide) ne61
  have e97 := s.square d97 q97 (by decide) (by decide) (by omega)
  have e3169 := s.square d3169 q3169 (by decide) (by decide) (by omega)
  let S : Finset ℕ := {5,13,61,97,3169}
  have five := s.five
  have sub : S⊆N.primeFactors := by
    intro x hx
    change x∈N.factorization.support
    rw [Finsupp.mem_support_iff]
    change N.factorization x≠0
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
  have count := card_le_factorization_of_sigma_sources s.perfect (by decide : Odd 3) Nat.prime_three S sub (by
    intro x hx
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · rw [five,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]; decide
    · rw [e13,sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]; decide
    · rw [e61,sigma_one_apply_prime_pow p61]; decide
    · rw [e97,sigma_one_apply_prime_pow q97]; decide
    · rw [e3169,sigma_one_apply_prime_pow q3169]; decide)
  have size : S.card=5 := by decide
  have even := Nat.even_iff.mp (even_away_five s.odd s.perfect five (by decide : 3≠5))
  have v3 : 6≤N.factorization 3 := by omega
  let e (q : ℕ) := if q=3 then 6 else if q=5 then 1 else 2
  have bound := index_bound s.perfect {3,5,13,61,97} e (by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> simp [e] <;> omega)
  exact (by decide +kernel : ¬(∏ q∈({3,5,13,61,97}:Finset ℕ),componentAbundancy q (e q))≤2) bound

/-- Both primes 13 and 61 are absent from every candidate in the two-high family. -/
theorem FiveThirdsSupplierChain.no_thirteen_sixty_one {N p : ℕ} (s : FiveThirdsSupplierChain N p) :
    ¬13∣N ∧ ¬61∣N := by
  refine ⟨fun h => ?_,no_sixty_one_component s⟩
  exact no_sixty_one_component s (s.step 13 h (by decide) (by decide) (by decide) (by have := s.p15; omega)
    61 p61 (by decide) (by decide))

/-- If the exponent length at three were divisible by three, its length-three
divisor sum would force the factor 13. -/
theorem FiveThirdsSupplierChain.three_not_dvd_three_length {N p : ℕ} (s : FiveThirdsSupplierChain N p) :
    ¬3∣N.factorization 3+1 := by
  intro h
  have pm := length_target (k:=2) s.perfect Nat.prime_three (by decide : Nat.Prime 13) (by decide) (by decide) h
  exact s.no_thirteen_sixty_one.1 (Nat.dvd_of_mem_primeFactors pm)

/-- An odd perfect number with exact Euler component 5 and divisor 13 or 61
has at least three distinct prime fourth powers. -/
theorem five_thirds_thirteen_or_sixty_one_three_high {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (factor : 13∣N ∨ 61∣N) :
    3≤(N.primeFactors.filter fun q => 4≤N.factorization q).card := by
  by_contra! cap
  obtain ⟨p,s⟩ := exists_five_thirds_supplier_chain ho hN h5 (Nat.le_of_lt_succ cap)
  exact factor.elim s.no_thirteen_sixty_one.1 s.no_thirteen_sixty_one.2

end OddPerfect.FiveThirds
