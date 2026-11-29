module

public import OddPerfect.QuestionTenBase29
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Distinct output primes in Ochem–Zelinsky Question 10 through conductor 500000

BRANCH_MAP: RELATED.
Closure: At most one prime input occurs on each of the 321 eligible unordered
supports, excluding a pair of distinct prime inputs in either orientation.

The full catalogue replay in `research/tools/q10_base29_check.py --full` supplies
the uniform upper bound on c₄. Catalogue completeness and the conductor
reduction are explicit in the premise. The finite square tests are kernel checked.
-/

public section

namespace OddPerfect.QuestionTen

/-- The uniform numerical consequence of the conductor reduction and the full
Cremona catalogue for distinct output primes congruent to one modulo three. -/
def FullCatalogueC4Bound : Prop :=
  ∀ x p r a : ℕ, p.Prime → r.Prime → p ≠ r → p % 3 = 1 → r % 3 = 1 →
    48*p*r < 500000 → 0 < a → x^2+x+1 = p^a*r → 16*(p^a*r-3) ≤ 8930659254345232

/-- Prime input tabulated by the product of the two output primes. The value
zero denotes an output support with no prime input. -/
def cataloguePrimeInput : ℕ → ℕ
  | 133 => 11
  | 553 => 23
  | 871 => 29
  | 2257 => 47
  | 2863 => 53
  | 6973 => 83
  | 8773 => 521
  | 1159 => 2819
  | _ => 0

private theorem seven_le_output {p : ℕ} (hp : p.Prime) (hp3 : p%3 = 1) : 7 ≤ p := by
  by_contra! h
  interval_cases p <;> norm_num at *

/-- Necessary small-divisor checks for primality. Only the forward implication
is used, so no largest-prime-factor assumption enters the certificate. -/
private def trialPass (n : ℕ) : Bool :=
  2 ≤ n && [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73].all
    (fun d => d ≤ 1 || n == d || n%d != 0)

private theorem prime_trialPass {n : ℕ} (hn : n.Prime) : trialPass n = true := by
  unfold trialPass
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  refine ⟨hn.two_le, fun d _ => ?_⟩
  by_cases hd : n%d = 0
  · rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero hd) with h | h
    · exact .inl (.inl (by omega))
    · exact .inl (.inr h.symm)
  · exact .inr hd

private def possiblePrimes (n : ℕ) : List ℕ :=
  (List.range n).filter (fun p => p%3 == 1 && trialPass p)

private theorem mem_possible {p n : ℕ} (hp : p.Prime) (h3 : p%3=1) (hlt : p<n) :
    p ∈ possiblePrimes n := by simp [possiblePrimes, hlt, h3, prime_trialPass hp]

/-- Bit i of a mask is set for the squares i modulo the corresponding modulus.
This short-circuits the square-root calculation on most discriminants. -/
private def residueMasks : List (ℕ × ℕ) :=
  [(64,144680414395695635), (63,288872697407275667), (65,20863489977805260307),
   (11,571), (17,107287), (19,199411), (23,340831), (29,332473075),
   (31,303908791), (37,96068509339), (41,1870503675703), (43,3678700564051), (47,4626135339999)]

private def squarePossible (d : ℕ) : Bool :=
  residueMasks.all (fun t => t.2.testBit (d%t.1))

private theorem squares_pass (x : ℕ) : squarePossible (x^2) = true := by
  have finite : ∀ t ∈ residueMasks, 0 < t.1 ∧
      ∀ j ∈ List.range t.1, t.2.testBit (j^2%t.1) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨hm, h⟩ := finite t ht
  exact (Nat.pow_mod x 2 t.1) ▸ h _ (List.mem_range.mpr (Nat.mod_lt _ hm))

/-- A row checks the square condition only after the exponent, invariant and residue tests. -/
private def checkInput (p r a : ℕ) : Bool :=
  let z := p^a*r
  let d := 4*z-3
  let x := (d.sqrt-1)/2
  if a = 0 ∨ 8930659254345232 < 16*(z-3) then true
  else if squarePossible d && d.sqrt^2 == d && trialPass x then
    decide (x = cataloguePrimeInput (p*r) ∧
      (a = 1 ∨ (p = 31 ∧ r = 283 ∧ a = 2) ∨ (p = 19 ∧ r = 61 ∧ a = 4)))
  else true

private def checkRow (p : ℕ) : Bool :=
  !(p%3 == 1 && trialPass p) || (possiblePrimes (10416/p+1)).all (fun r =>
    p == r || (List.range 17).all (checkInput p r))

/-- Checking 100 consecutive outer values at a time keeps kernel reduction small. -/
private def checkBlock (k : ℕ) : Bool :=
  (List.range 100).all (fun d => checkRow (100*k+d))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check_all_blocks (k : Fin 15) : checkBlock k = true := by
  obtain ⟨k, hk⟩ := k
  change checkBlock k = true
  interval_cases k <;> decide +kernel

private theorem finite_catalogue_check {p r a : ℕ} (hp : p.Prime) (hp3 : p%3=1) (hpb : p<1489)
    (hr : r ∈ possiblePrimes (10416/p+1)) (hne : p ≠ r) (ha : a ∈ List.range 17)
    (hapos : 0<a) (hcap : 16*(p^a*r-3) ≤ 8930659254345232) :
    let d := 4*(p^a*r)-3
    let x := (d.sqrt-1)/2
    squarePossible d = true → d.sqrt^2 = d → x.Prime → x = cataloguePrimeInput (p*r) ∧
      (a = 1 ∨ (p = 31 ∧ r = 283 ∧ a = 2) ∨ (p = 19 ∧ r = 61 ∧ a = 4)) := by
  dsimp only
  intro hmod hs hx
  have hblock := check_all_blocks ⟨p/100, by omega⟩
  have hrow := List.all_eq_true.mp hblock (p%100) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change checkRow (100*(p/100)+p%100) = true at hrow
  rw [show 100*(p/100)+p%100 = p by omega] at hrow
  have hall : (possiblePrimes (10416/p+1)).all (fun r => p == r || (List.range 17).all (checkInput p r)) = true := by
    simpa [checkRow, hp3, prime_trialPass hp] using hrow
  have hb := List.all_eq_true.mp hall r hr
  simp only [beq_iff_eq, Bool.or_eq_true] at hb
  have hr' := hb.resolve_left hne
  have hw := List.all_eq_true.mp hr' a ha
  simpa [checkInput, hapos.ne', Nat.not_lt_of_ge hcap, hmod, hs, prime_trialPass hx] using hw

/-- The full list of prime inputs is encoded by the support product. Exactly
two ordered supports can have exponent larger than one. -/
theorem prime_input_of_full_catalogue (hc : FullCatalogueC4Bound) {x p r a : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hp3 : p%3 = 1) (hr3 : r%3 = 1) (hlim : 48*p*r < 500000) (ha : 0<a)
    (he : x^2+x+1 = p^a*r) : x = cataloguePrimeInput (p*r) ∧
      (a = 1 ∨ (p = 31 ∧ r = 283 ∧ a = 2) ∨ (p = 19 ∧ r = 61 ∧ a = 4)) := by
  have cap := hc x p r a hp hr hne hp3 hr3 hlim ha he
  have hp7 := seven_le_output hp hp3
  have hr7 := seven_le_output hr hr3
  have hab : a < 17 := by
    by_contra! h
    have hw := (Nat.pow_le_pow_left hp7 17).trans (Nat.pow_le_pow_right hp.pos h)
    have large := Nat.mul_le_mul hw hr7
    norm_num at large
    omega
  have hpr : p*r ≤ 10416 := by
    rw [Nat.mul_assoc] at hlim
    omega
  have hpbound : p < 1489 := by
    have h := Nat.mul_le_mul_left p hr7
    omega
  have hrbound : r < 10416/p + 1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using hpr))
  have hd : 4*(p^a*r) = (2*x+1)^2+3 := by nlinarith only [he]
  have hroot : (4*(p^a*r)-3).sqrt = 2*x+1 := by rw [hd, Nat.add_sub_cancel, Nat.sqrt_eq']
  have hs : (4*(p^a*r)-3).sqrt^2 = 4*(p^a*r)-3 := by rw [hroot, hd, Nat.add_sub_cancel]
  have ht := finite_catalogue_check hp hp3 hpbound (mem_possible hr hr3 hrbound) hne
    (List.mem_range.mpr hab) ha cap (hs ▸ squares_pass _) hs
  change Nat.Prime (((4*(p^a*r)-3).sqrt-1)/2) → _ at ht
  have hx' : Nat.Prime (((4*(p^a*r)-3).sqrt-1)/2) := by
    rwa [hroot, show (2*x+1-1)/2 = x by omega]
  simpa only [hroot, show (2*x+1-1)/2 = x by omega] using ht hx'

/-- In the full catalogue range two prime inputs supported by the same two
primes coincide, allowing each equation to use its own ordering. -/
theorem prime_inputs_equal_of_full_catalogue (hc : FullCatalogueC4Bound)
    {x y p r a b : ℕ} (hx : x.Prime) (hy : y.Prime) (hp : p.Prime) (hr : r.Prime)
    (hne : p ≠ r) (hp3 : p%3 = 1) (hr3 : r%3 = 1) (hlim : 48*p*r < 500000)
    (ha : 0<a) (hb : 0<b) (hex : x^2+x+1 = p^a*r ∨ x^2+x+1 = r^a*p)
    (hey : y^2+y+1 = p^b*r ∨ y^2+y+1 = r^b*p) : x = y := by
  have determine {z c : ℕ} (hz : z.Prime) (hcpos : 0<c)
      (he : z^2+z+1 = p^c*r ∨ z^2+z+1 = r^c*p) : z = cataloguePrimeInput (p*r) := by
    rcases he with h | h
    · exact (prime_input_of_full_catalogue hc hz hp hr hne hp3 hr3 hlim hcpos h).1
    · have hlim' : 48*r*p < 500000 := by simpa [Nat.mul_right_comm] using hlim
      simpa [Nat.mul_comm] using
        (prime_input_of_full_catalogue hc hz hr hp hne.symm hr3 hp3 hlim' hcpos h).1
  exact (determine hx ha hex).trans (determine hy hb hey).symm

end OddPerfect.QuestionTen
