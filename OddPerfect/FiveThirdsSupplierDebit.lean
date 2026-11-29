module

public import OddPerfect.FiveThirdsSupplierHeightCeiling
public import OddPerfect.FiveThirdsFiftyTwoCapacity
import all OddPerfect.FiveThirdsFiftyTwoCapacity

/-!
# The contribution of the other bases to the selected supplier's valuation

BRANCH_MAP: A1. At most seven external component lengths can contribute
their valuations at 61. Each is bounded by the number of available primes
one modulo 61. A total charge of seven at each such prime therefore covers
all length contributions, even for the selected nonidentity supplier.
-/

public section
namespace OddPerfect.FiveThirds.SupplierHeight
open ArithmeticFunction Finset

/-- Charge all component length valuations to the identity bases.
At the other bases only a possible fifth-power valuation is charged. -/
@[expose] def externalCharge (p : ℕ) : ℕ :=
  if 61 ∣ p-1 then 7 else (p^5-1).factorization 61

private theorem mem_sixty_one {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v) :
    61 ∈ v.primeFactors := Nat.mem_primeFactors.mpr
  ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩

/-- All 61 supply fits within the fifth-power charges and the seven
assigned to each external base congruent to one modulo 61. -/
theorem cofactor_exponent_le_external_charges {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (small : v.primeFactors.card ≤ 8) :
    v.factorization 61 ≤ 1 + (v.primeFactors.erase 61).sum externalCharge := by
  let A := v.primeFactors.erase 61
  let C := A.filter (fun p => 61 ∣ p-1)
  let F := fun p : ℕ => if 61 ∣ p-1 then 0 else (p^5-1).factorization 61
  let I := fun p : ℕ => if 61 ∣ p-1 then 7 else 0
  have belongs : fiftyTwoOutside v ⊆ A := by
    intro p hp
    obtain ⟨pm,other⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun eq => other (by simp [eq]),pm⟩
  have ids : ((fiftyTwoOutside v).filter (fun p => 61 ∣ p-1)).card ≤ C.card :=
    card_le_card (filter_subset_filter _ belongs)
  have room : A.card ≤ 7 := by
    dsimp [A]
    rw [card_erase_of_mem (mem_sixty_one hv h)]
    omega
  have point {p : ℕ} (pm : p ∈ fiftyTwoOutside v) :
      (sigma 1 (p^v.factorization p)).factorization 61 ≤ F p + C.card := by
    have pv := (mem_filter.mp pm).1
    have rem := cofactor_exponents_mod_six hv h hs pv
    have odd := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ v.factorization p+1)
    have three := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ v.factorization p+1)
    rw [sixty_one_component_weight (Nat.prime_of_mem_primeFactors pv) ((odd.mul_left odd).mul_left three)]
    have len := (length_le_targets_61 hv h pv).trans ids
    by_cases identity : 61 ∣ p-1
    · simpa [sixtyOneWeight,F,identity] using len
    · by_cases active : 5 ∣ v.factorization p+1 ∧ 61 ∣ p^5-1
      · simpa [sixtyOneWeight,F,identity,active] using Nat.add_le_add_left len ((p^5-1).factorization 61)
      · simp [sixtyOneWeight,F,identity,active]
  have sumI : A.sum I = C.card * 7 := by
    dsimp [I,C]
    rw [← sum_filter]
    simp
  have total : (fiftyTwoOutside v).sum (fun p => (sigma 1 (p^v.factorization p)).factorization 61) ≤
      A.sum externalCharge := calc
    _ ≤ (fiftyTwoOutside v).sum (fun p => F p+C.card) := sum_le_sum (fun _ mem => point mem)
    _ ≤ A.sum (fun p => F p+C.card) := sum_le_sum_of_subset belongs
    _ = A.sum F + A.card * C.card := by simp [sum_add_distrib]
    _ ≤ A.sum F + C.card * 7 := by
      rw [Nat.mul_comm C.card 7]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right C.card room) _
    _ = A.sum externalCharge := by
      rw [← sumI, ← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      by_cases hp : 61 ∣ p-1 <;> simp [externalCharge,hp]
  rw [← outside_sixty_one_supply hv h hs]
  exact Nat.add_le_add_left total 1

/-- A length divisor at 61 gives the valuation of the nonidentity
supplier after subtracting the certified total for all the other primes. -/
theorem supplier_valuation_of_other_charges {v s n B : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (small : v.primeFactors.card ≤ 8) (ms : s ∈ v.primeFactors.erase 61)
    (nonidentity : ¬61 ∣ s-1) (len : n ∣ v.factorization 61+1)
    (debit : ((v.primeFactors.erase 61).erase s).sum externalCharge ≤ B) :
    n-(B+2) ≤ (s^5-1).factorization 61 := by
  have total := cofactor_exponent_le_external_charges hv h hs small
  have split : ((v.primeFactors.erase 61).erase s).sum externalCharge + externalCharge s =
      (v.primeFactors.erase 61).sum externalCharge := sum_erase_add _ _ ms
  have own : externalCharge s = (s^5-1).factorization 61 := ite_eq_right nonidentity
  have count := Nat.le_of_dvd (Nat.succ_pos _) len
  omega

/-- Five of the six other primes have nonidentity valuation at most seven.
One exceptional prime can have valuation seventeen. -/
theorem charge_sum_le_fifty_two {S : Finset ℕ} {t : ℕ} (room : S.card ≤ 6)
    (ordinary : ∀ p ∈ S, p ≠ t → ¬61 ∣ p-1 → (p^5-1).factorization 61 ≤ 7)
    (exceptional : t ∈ S → ¬61 ∣ t-1 → (t^5-1).factorization 61 ≤ 17) :
    S.sum externalCharge ≤ 52 := by
  have seven {p} (pm : p ∈ S) (ne : p ≠ t) : externalCharge p ≤ 7 := by
    by_cases id : 61 ∣ p-1
    · simp [externalCharge,id]
    · simpa [externalCharge,id] using ordinary p pm ne id
  by_cases tm : t ∈ S
  · have room' : (S.erase t).card ≤ 5 := by rw [card_erase_of_mem tm]; omega
    have subtotal := sum_le_card_nsmul (S.erase t) externalCharge 7 (fun p pm =>
      seven (mem_of_mem_erase pm) (ne_of_mem_erase pm))
    have usual : (S.erase t).sum externalCharge ≤ (S.erase t).card*7 := by simpa using subtotal
    have high : externalCharge t ≤ 17 := by
      by_cases id : 61 ∣ t-1
      · simp [externalCharge,id]
      · simpa [externalCharge,id] using exceptional tm id
    have split : (S.erase t).sum externalCharge + externalCharge t = S.sum externalCharge :=
      sum_erase_add _ _ tm
    omega
  · have subtotal := sum_le_card_nsmul S externalCharge 7 (fun p pm =>
      seven pm (fun eq => tm (eq ▸ pm)))
    have usual : S.sum externalCharge ≤ S.card*7 := by simpa using subtotal
    omega

/-- One exceptional nonidentity fifth-power valuation up to seventeen and
five standard valuations up to seven force a lift at height n−54. -/
theorem supplier_valuation_of_seven_seventeen {v s n t : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (small : v.primeFactors.card ≤ 8) (ms : s ∈ v.primeFactors.erase 61)
    (nonidentity : ¬61 ∣ s-1) (len : n ∣ v.factorization 61+1)
    (ordinary : ∀ p ∈ (v.primeFactors.erase 61).erase s, p ≠ t →
      ¬61 ∣ p-1 → (p^5-1).factorization 61 ≤ 7)
    (exceptional : t ∈ (v.primeFactors.erase 61).erase s →
      ¬61 ∣ t-1 → (t^5-1).factorization 61 ≤ 17) :
    n-54 ≤ (s^5-1).factorization 61 := by
  have room : ((v.primeFactors.erase 61).erase s).card ≤ 6 := by
    rw [card_erase_of_mem ms, card_erase_of_mem (mem_sixty_one hv h)]
    omega
  exact supplier_valuation_of_other_charges hv h hs small ms nonidentity len
    (charge_sum_le_fifty_two room ordinary exceptional)

/-- The rank height at 2766 rules out every length divisor above 2819
when the other sources have forced the n−54 supplier valuation. -/
theorem length_le_2819_of_supplier_valuation {v s n : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (small : v.primeFactors.card ≤ 8) (ms : s ∈ v.primeFactors)
    (large : 10^32 < s) (len : n ∣ v.factorization 61+1)
    (valuation : n-54 ≤ (s^5-1).factorization 61) : n ≤ 2819 := by
  by_contra! above
  have lower := Nat.le_of_dvd (Nat.succ_pos _) len
  have prime : Nat.Prime 61 := by decide
  have nonzero : s^5-1 ≠ 0 := by
    have := one_lt_pow₀ (Nat.prime_of_mem_primeFactors ms).one_lt (by decide : (5:ℕ)≠0)
    omega
  exact cofactor_lift_ceiling hv h hs small ms large (by omega) ms
    ((prime.pow_dvd_iff_le_factorization nonzero).mpr (by omega))

/-- With the standard and exceptional budgets on the remaining bases,
every actual length divisor at 61 is at most 2819. -/
theorem length_le_2819_of_seven_seventeen {v s n t : ℕ} (hv : 0 < v)
    (h : 61*sigma 1 v = 65*v) (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61)
    (small : v.primeFactors.card ≤ 8) (ms : s ∈ v.primeFactors.erase 61)
    (large : 10^32 < s) (nonidentity : ¬61 ∣ s-1) (len : n ∣ v.factorization 61+1)
    (ordinary : ∀ p ∈ (v.primeFactors.erase 61).erase s, p ≠ t →
      ¬61 ∣ p-1 → (p^5-1).factorization 61 ≤ 7)
    (exceptional : t ∈ (v.primeFactors.erase 61).erase s →
      ¬61 ∣ t-1 → (t^5-1).factorization 61 ≤ 17) : n ≤ 2819 :=
  length_le_2819_of_supplier_valuation hv h hs small (mem_of_mem_erase ms) large len
    (supplier_valuation_of_seven_seventeen hv h hs small ms nonidentity len ordinary exceptional)

end OddPerfect.FiveThirds.SupplierHeight
