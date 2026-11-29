module

public import OddPerfect.FiveThirdsSuppliers
import OddPerfect.IndexSieveCore
import OddPerfect.OrderTable

/-!
# Short lengths at 29 and 251 in the recurring five-thirds support

BRANCH_MAP: ROOT (five-thirds).
Closure: Certified forbidden outputs exclude every positive even exponent
below 46 at 29 and below 28 at 251 when the other small primes are fixed.
-/

public section

namespace OddPerfect.FiveThirds
open ArithmeticFunction Finset

-- Each row provides a base and the prime-power factorization of a known
-- multiplicative order. The kernel also checks the order's prime factors.
private def primeTable : OrderTable := .leaf [
  (521, 3, [(2,3), (5,1), (13,1)]),
  (593, 3, [(2,4), (37,1)]),
  (883, 2, [(2,1), (3,2), (7,2)]),
  (1471, 6, [(2,1), (3,1), (5,1), (7,2)]),
  (1609, 7, [(2,3), (3,1), (67,1)]),
  (1867, 2, [(2,1), (3,1), (311,1)]),
  (2281, 7, [(2,3), (3,1), (5,1), (19,1)]),
  (3911, 13, [(2,1), (5,1), (17,1), (23,1)]),
  (8243, 2, [(2,1), (13,1), (317,1)]),
  (9601, 13, [(2,7), (3,1), (5,2)]),
  (11173, 5, [(2,2), (3,1), (7,2), (19,1)]),
  (36767, 5, [(2,1), (31,1), (593,1)]),
  (309277, 2, [(2,2), (3,2), (11,2), (71,1)]),
  (732541, 10, [(2,2), (3,1), (5,1), (29,1), (421,1)]),
  (907363, 2, [(2,1), (3,5), (1867,1)]),
  (1386659, 2, [(2,1), (7,1), (13,1), (19,1), (401,1)]),
  (2866417, 13, [(2,4), (3,1), (7,1), (19,1), (449,1)]),
  (14517809, 3, [(2,4), (907363,1)]),
  (349371313, 5, [(2,4), (3,1), (883,1), (8243,1)]),
  (1984563001, 29, [(2,3), (3,2), (5,3), (7,1), (17,2), (109,1)]),
  (131327761273, 5, [(2,3), (3,1), (23,1), (83,1), (2866417,1)]),
  (251059142817757, 49583169107070, [(1609,1), (1471,1), (251,1)]),
  (62779574892815645663533519513, 58741309043226835852278478919, [(11173,1), (9601,1), (1609,1), (1471,1)]),
  (249180043038801367302733789834105034017, 110656630570529740107980146469042348012, [(1984563001,1), (349371313,1), (14517809,1)])]

private theorem primeTable_checked : primeTable.bank.Certified :=
  primeTable.certified_of_check (by decide +kernel)

-- Each pair gives a length divisor and a forbidden prime in the geometric sum.
private def outputs29 : List (ℕ × ℕ) :=
  [(3,67), (5,732541), (7,7), (11,23), (13,521), (17,3911), (19,1386659), (23,131327761273), (29,59), (31,36767), (37,149), (41,83), (43,173)]

private def outputs251 : List (ℕ × ℕ) :=
  [(3,43), (5,5), (7,251059142817757), (11,309277), (13,62779574892815645663533519513), (17,249180043038801367302733789834105034017), (19,2281), (23,47)]

private def forbidden (p : ℕ) (row : ℕ × ℕ) : Bool :=
  let (d,q) := row
  decide (0 < d ∧ q ∣ ∑ i ∈ range d, p^i) &&
    (if q < 512 then decide q.Prime else primeTable.bank.contains q) &&
    decide (¬q ∣ 13*61^3) &&
    decide (q % 3 = 1 ∨ (q < 1386660 ∧ q ∉ ({131,21491,29,251,5231} : Finset ℕ)))

private theorem floor_of_outputs {t p bound : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q % 3 = 2)
    (hsmall : ∀ q ∈ t.primeFactors, q < 1386660 → q ∈ ({131,21491,29,251,5231} : Finset ℕ))
    (hp : p ∈ t.primeFactors) (rows : List (ℕ × ℕ)) (hout : rows.all (forbidden p))
    (coverage : ∀ i : Fin bound, 0 < i.val → i.val % 2 = 0 →
      rows.any (fun row => decide (row.1 ∣ i.val + 1)) = true) : bound ≤ t.factorization p := by
  by_contra! hlt
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpos := hpr.factorization_pos_of_dvd ht (Nat.dvd_of_mem_primeFactors hp)
  have he := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp hsq p hpr)
  obtain ⟨⟨d,q⟩,hm,hd⟩ := List.any_eq_true.mp (coverage ⟨_,hlt⟩ hpos he)
  have H := List.all_eq_true.mp hout (d,q) hm
  simp only [forbidden, Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨hdpos,hblock⟩,hprime⟩,haway⟩,hbad⟩ := H
  have hq : q.Prime := by
    split at hprime
    · exact of_decide_eq_true hprime
    · exact primeTable.bank.prime_of_contains primeTable_checked hprime
  have hshort : q ∣ sigma 1 (p^(d-1)) := by
    rw [sigma_one_apply_prime_pow hpr, Nat.sub_add_cancel hdpos]; exact hblock
  have hfull := hshort.trans (sigma_dvd_of_length_dvd hpr hdpos (of_decide_eq_true hd))
  have hsig : q ∣ sigma 1 t := hfull.trans (by
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht]
    exact dvd_prod_of_mem _ hp)
  have hdvd := (hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hsig (131*21491))).resolve_left haway
  have hmem := Nat.mem_primeFactors.mpr ⟨hq,hdvd,ht⟩
  rcases hbad with hmod | ⟨hlo, hmiss⟩
  · have := hs q hmem; omega
  · exact hmiss (hsmall q hmem hlo)

/-- The two fixed exponents must be at least 46 and 28 if every other
residual prime is at least 1,386,660. -/
theorem prefix_fixed_exponent_floors {t : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q % 3 = 2)
    (hsmall : ∀ q ∈ t.primeFactors, q < 1386660 → q ∈ ({131,21491,29,251,5231} : Finset ℕ))
    (h29 : 29 ∈ t.primeFactors) (h251 : 251 ∈ t.primeFactors) :
    46 ≤ t.factorization 29 ∧ 28 ≤ t.factorization 251 := by
  exact ⟨floor_of_outputs ht hsq h hs hsmall h29 outputs29 (by decide +kernel) (by decide +kernel),
    floor_of_outputs ht hsq h hs hsmall h251 outputs251 (by decide +kernel) (by decide +kernel)⟩

end OddPerfect.FiveThirds
