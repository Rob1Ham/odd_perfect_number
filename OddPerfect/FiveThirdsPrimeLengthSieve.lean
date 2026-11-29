module

public import OddPerfect.FiveThirdsPrimeLengthSieveRows
import all OddPerfect.FiveThirdsPrimeLengthSieveRows
public import OddPerfect.FiveThirdsCofactor
import all OddPerfect.FiveThirdsSixtyOneLengths
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.List.Prime

/-!
# The 819 possible prime exponent lengths at 61

BRANCH_MAP: A1. Closure: a forbidden divisor of the geometric sum excludes
every row in the sieve. Within the proven height range, a prime length
five modulo six other than 191 must belong to the 819-element list below.
Membership records a necessary condition for an eleven-prime witness.
-/

public section
namespace OddPerfect.FiveThirds
open ArithmeticFunction Mathlib.Tactic.Primality PrimeLengthSieve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
/-- The three sources supply witnesses at 371 different indices. -/
theorem PrimeLengthSieve.row_indices_count : (rows.map Prod.fst).length = 371 ∧ (rows.map Prod.fst).Nodup := by
  decide +kernel

/-- Each output prime divides its geometric sum at 61. This arithmetic
certificate applies independently of any cofactor or residue hypothesis. -/
theorem sixty_one_prime_sieve_row_dvd_sum {r : ℕ × ℕ} (row : r ∈ rows) :
    r.2 ∣ ∑ i ∈ Finset.range r.1, (61 : ℕ)^i := by
  obtain ⟨prime,_,big,_,power⟩ := row_checked row
  have eq : 61^r.1 ≡ 1 [MOD r.2] := by
    change 61^r.1 % r.2 = 1 % r.2
    rw [← powMod_def, power, Nat.mod_eq_of_lt (by omega : 1 < r.2)]
  have dvd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 61))).mp eq.symm
  rw [← geom_sum_mul_of_one_le (by decide : 1 ≤ 61)] at dvd
  exact (prime.dvd_mul.mp dvd).resolve_right (fun away =>
    (Nat.le_of_dvd (by decide : 0 < 61-1) away).not_gt (by omega))

/-- Every certified index is excluded as a divisor of the actual length.
This holds for every support size in the one-modulo-three cofactor branch. -/
theorem sixty_one_prime_sieve_row_excluded {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) {r : ℕ × ℕ} (row : r ∈ rows) :
    ¬r.1 ∣ v.factorization 61+1 := by
  obtain ⟨prime,pos,big,residue,_⟩ := row_checked row
  apply length_excludes_output hv h hs pos prime residue (by omega)
    (fun dvd => (Nat.le_of_dvd (by decide : 0 < 65) dvd).not_gt big)
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61), Nat.sub_add_cancel pos]
  exact sixty_one_prime_sieve_row_dvd_sum row

/-- Every composite integer in the height range has a prime factor at most
146. The factorial tests all of those prime factors at once. -/
@[expose] def primeLengthTrialProduct : ℕ := 117499720439091082394795827163851716458059626095095089986332811032878850206552392125984170354456588787206137541623641592892713800361142894297576474973649309989915800122274950466132528824767026591868029083847822165619507200000000000000000000000000000000000

private theorem trial_product_eq : primeLengthTrialProduct = Nat.factorial 146 := by decide +kernel

/-- Multiplying the certified prime indices replaces a linear search in the
row table with a single divisibility test for each candidate. -/
@[expose] def primeLengthExcludedProduct : ℕ := 33627292774426717473869027841699466555159293819883040814277837038182431262848685854005615220265565667458158688124224009780589430101195056804640763128885719501006902577105766773419506525349384906834722021896656104542646133611519832756060904988015685864945269194892087133635188648138494702588019185258804165746629582847204623115059215872777524127018285638579795383480537877479003784495033928316831125679650938644134397583965449045139641715168409009969209511545370966590871382925772999889493723858398858631095918173116638888514480105626917503694630512171755833956904809956725144869031262888343749511055966244322652248799862348790192759156818813203436401522003484557135691431546735316625048389654611716010432388508892445064447044432001561657773418595037878886252671210307270280433654810870530496144760802755828598394150076577692087974499540933522201622640498918240680155245608310269841173167745567748228518264436135463588205924367487144466205065615822911696797006023942525833610643538952299824472135949406878875094286965506691990447195194122130577123438810051624839961432582742386288517475333093821740705213966931408856225689400673641052587363528787319577713514550658988247200598118243455902372654568064582291647163643751988386414247258833811492178314643038629408537062290827296658679266134300925308581223611641237629246276335842686665083387626461935146840800175930174062769420942933966762278468783176580758783849

set_option maxRecDepth 10000 in
private theorem excluded_product_eq : primeLengthExcludedProduct = (rows.map Prod.fst).prod := by
  decide +kernel

private theorem prime_of_trial_product {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 21533)
    (cop : n.Coprime primeLengthTrialProduct) : n.Prime := by
  rw [trial_product_eq] at cop
  have least := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp cop
  by_contra composite
  have bound := Nat.minFac_sq_le_self (by omega : 0 < n) composite
  have lower := Nat.pow_le_pow_left (show 147 ≤ n.minFac by omega) 2
  norm_num at lower
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem row_index_prime {r : ℕ × ℕ} (h : r ∈ rows) : r.1.Prime := by
  have checked : rows.all (fun r => decide
      (2 ≤ r.1 ∧ r.1 ≤ 21533 ∧ r.1.Coprime primeLengthTrialProduct)) = true := by decide +kernel
  obtain ⟨lo,hi,cop⟩ := of_decide_eq_true (List.all_eq_true.mp checked r h)
  exact prime_of_trial_product lo hi cop

@[expose] def primeLengthPass (n : ℕ) : Bool :=
  decide (n.Coprime primeLengthTrialProduct) && (n != 191) && decide (¬n ∣ primeLengthExcludedProduct)

/-- Generate the admissible residue class, require a prime, and remove 191
and every index that forces a forbidden prime in the actual divisor sum. -/
@[expose] def sixtyOnePrimeLengthCandidates : List ℕ :=
  ((List.range 3558).map (fun i => 191+6*i)).filter primeLengthPass

/-- Every counted prime occurs exactly once in the range enumeration. -/
theorem sixty_one_prime_length_candidates_nodup : sixtyOnePrimeLengthCandidates.Nodup := by
  apply List.Nodup.filter
  apply List.Nodup.map (fun a b h => by omega)
  exact List.nodup_range

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
/-- The prime, residue, and factor checks leave exactly 819 indices. -/
theorem sixty_one_prime_length_candidates_count : sixtyOnePrimeLengthCandidates.length = 819 := by
  decide +kernel

private theorem lower_end_removed :
    (List.range 7).all (fun i => !(primeLengthPass (191+6*i))) = true := by decide +kernel
private theorem upper_end_removed :
    (List.range 2).all (fun i => !(primeLengthPass (191+6*(3556+i)))) = true := by decide +kernel

/-- Every candidate in the list lies between its first and last indices. -/
theorem sixty_one_prime_length_candidate_bounds {L : ℕ} (h : L ∈ sixtyOnePrimeLengthCandidates) :
    233 ≤ L ∧ L ≤ 21521 := by
  obtain ⟨generated,passes⟩ := List.mem_filter.mp h
  obtain ⟨i,ir,rfl⟩ := List.mem_map.mp generated
  have hmax := List.mem_range.mp ir
  constructor
  · by_contra! lt
    have bad := List.all_eq_true.mp lower_end_removed i (List.mem_range.mpr (by omega))
    simp [passes] at bad
  · by_contra! lt
    have bad := List.all_eq_true.mp upper_end_removed (i-3556) (List.mem_range.mpr (by omega))
    have eq : 3556+(i-3556)=i := by omega
    simp [eq,passes] at bad

/-- Every enumerated index is prime. -/
theorem sixty_one_prime_length_candidate_prime {L : ℕ} (h : L ∈ sixtyOnePrimeLengthCandidates) :
    L.Prime := by
  obtain ⟨lo,hi⟩ := sixty_one_prime_length_candidate_bounds h
  have passes := (List.mem_filter.mp h).2
  exact prime_of_trial_product (by omega) (by omega)
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passes).1).1)

/-- A genuine prime exponent length in the given range must pass the full
sieve. The hypothesis at 191 permits independent use of its interval proof. -/
theorem sixty_one_prime_length_mem_sieve {v : ℕ} (hv : 0 < v) (balance : 61*sigma 1 v = 65*v)
    (hs : ∀ q ∈ v.primeFactors, q%3=1 → q=61) (prime : (v.factorization 61+1).Prime)
    (lower : 191 ≤ v.factorization 61+1) (upper : v.factorization 61+1 ≤ 21533)
    (residue : (v.factorization 61+1)%6 = 5) (no191 : ¬191 ∣ v.factorization 61+1) :
    v.factorization 61+1 ∈ sixtyOnePrimeLengthCandidates := by
  let L := v.factorization 61+1
  change L.Prime at prime
  change 191 ≤ L at lower
  change L ≤ 21533 at upper
  change L%6 = 5 at residue
  change ¬191 ∣ L at no191
  have gen : L ∈ (List.range 3558).map (fun i => 191+6*i) := by
    refine List.mem_map.mpr ⟨(L-191)/6,List.mem_range.mpr (by omega),?_⟩
    omega
  have neq : L ≠ 191 := fun eq => no191 (by rw [eq])
  apply List.mem_filter.mpr
  refine ⟨gen, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,bne_iff_ne.mpr neq⟩,
    decide_eq_true ?_⟩⟩
  · rw [trial_product_eq]
    exact prime.coprime_factorial_of_lt (by omega)
  · rw [excluded_product_eq]
    intro dvd
    obtain ⟨k,mem,div⟩ := prime.prime.dvd_prod_iff.mp dvd
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    subst k
    have same := (Nat.prime_dvd_prime_iff_eq prime (row_index_prime hr)).mp div
    apply sixty_one_prime_sieve_row_excluded hv balance hs hr
    change r.1 ∣ L
    rw [← same]

end OddPerfect.FiveThirds
