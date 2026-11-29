module

public import OddPerfect.FiveThirdsGapFloors
public import OddPerfect.FiveThirdsPrefixCandidates
public import OddPerfect.FiveThirdsPrefixWindow
import all OddPerfect.FiveThirdsGapFloors

/-!
# Additional fourth-prime floors for the recurring support

BRANCH_MAP: ROOT (five-thirds).
Closure: A second divisor can make a candidate exponent impossible even when
both divisors separately lie in the allowed range. All primality, divisibility
and index comparisons used here are checked in Lean.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

-- Multiplicative order certificates for the supplementary prime outputs.
@[expose] def gapPairPrimeTable : OrderTable := (.branch 47956483 (.branch 19759 (.branch 2039 (.branch 1087 (.leaf [
  (523, 2, [(2,1), (3,2), (29,1)]),
  (751, 3, [(2,1), (3,1), (5,3)]),
  (811, 243, [(2,1), (3,4)]),
  (821, 2, [(2,2), (5,1), (41,1)]),
  (857, 3, [(2,3), (107,1)]),
  (953, 86, [(2,3), (7,1)]),
  (983, 5, [(2,1), (491,1)]),
  (1019, 2, [(2,1), (509,1)]),
  (1039, 3, [(2,1), (3,1), (173,1)]),
  (1049, 3, [(2,3), (131,1)])]) (.leaf [
  (1087, 3, [(2,1), (3,1), (181,1)]),
  (1091, 2, [(2,1), (5,1), (109,1)]),
  (1193, 3, [(2,3), (149,1)]),
  (1217, 910, [(2,6)]),
  (1231, 3, [(2,1), (3,1), (5,1), (41,1)]),
  (1553, 3, [(2,4), (97,1)]),
  (1597, 14, [(2,2), (3,1), (7,1)]),
  (1601, 828, [(2,6)]),
  (1613, 1581, [(2,2), (13,1)]),
  (1999, 979, [(2,1), (3,3)])])) (.branch 4657 (.leaf [
  (2039, 7, [(2,1), (1019,1)]),
  (2069, 2, [(2,2), (11,1), (47,1)]),
  (2617, 5, [(2,3), (3,1), (109,1)]),
  (2753, 1037, [(2,6)]),
  (2851, 2555, [(2,1), (3,1), (5,2)]),
  (3733, 2, [(2,2), (3,1), (311,1)]),
  (3851, 2048, [(2,1), (5,2), (7,1)]),
  (4079, 11, [(2,1), (2039,1)]),
  (4129, 3318, [(2,5), (3,1)]),
  (4139, 2, [(2,1), (2069,1)])]) (.leaf [
  (4657, 15, [(2,4), (3,1), (97,1)]),
  (6547, 2, [(2,1), (3,1), (1091,1)]),
  (6569, 3, [(2,3), (821,1)]),
  (6833, 2708, [(2,4), (7,1)]),
  (6997, 986, [(2,2), (3,1), (11,1)]),
  (7369, 7, [(2,3), (3,1), (307,1)]),
  (9013, 5, [(2,2), (3,1), (751,1)]),
  (9733, 2, [(2,2), (3,1), (811,1)]),
  (12809, 3, [(2,3), (1601,1)]),
  (14747, 161, [(2,1), (73,1)]),
  (19661, 2, [(2,2), (5,1), (983,1)])]))) (.branch 363397 (.branch 62791 (.leaf [
  (19759, 15287, [(2,1), (3,1), (37,1)]),
  (23431, 16967, [(2,1), (3,1), (5,1), (11,1)]),
  (28591, 3, [(2,1), (3,1), (5,1), (953,1)]),
  (30059, 16480, [(2,1), (7,1), (19,1)]),
  (32251, 31676, [(2,1), (3,1), (5,3)]),
  (39323, 2, [(2,1), (19661,1)]),
  (47977, 7, [(2,3), (3,1), (1999,1)]),
  (52747, 37588, [(2,1), (3,1), (59,1)]),
  (54787, 2, [(2,1), (3,1), (23,1), (397,1)]),
  (56611, 30196, [(2,1), (3,2), (5,1), (17,1)])]) (.leaf [
  (62791, 4617, [(2,1), (3,1), (5,1), (7,1), (13,1)]),
  (64879, 6, [(2,1), (3,1), (11,1), (983,1)]),
  (70181, 31465, [(2,2), (5,1), (11,2)]),
  (101681, 74831, [(2,4), (5,1), (31,1)]),
  (161459, 7593, [(2,1), (11,1), (41,1)]),
  (177043, 2, [(2,1), (3,1), (19,1), (1553,1)]),
  (271967, 77527, [(2,1), (17,1), (19,1)]),
  (287863, 3, [(2,1), (3,1), (47977,1)]),
  (304039, 123628, [(2,1), (3,2), (7,1), (19,1)]),
  (322919, 7, [(2,1), (161459,1)])])) (.branch 2105431 (.leaf [
  (363397, 6, [(2,2), (3,1), (11,1), (2753,1)]),
  (464767, 5, [(2,1), (3,1), (71,1), (1091,1)]),
  (528821, 449785, [(2,2), (5,1), (137,1)]),
  (539003, 351462, [(2,1), (17,1), (83,1)]),
  (645839, 31, [(2,1), (322919,1)]),
  (707857, 5, [(2,4), (3,1), (14747,1)]),
  (713981, 3, [(2,2), (5,1), (29,1), (1231,1)]),
  (1066987, 11, [(2,1), (3,3), (19759,1)]),
  (1161037, 2, [(2,2), (3,2), (32251,1)]),
  (1427963, 2, [(2,1), (713981,1)])]) (.leaf [
  (2105431, 11, [(2,1), (3,1), (5,1), (70181,1)]),
  (2370917, 1648472, [(2,2), (457,1)]),
  (2831429, 2, [(2,2), (707857,1)]),
  (4747231, 6, [(2,1), (3,2), (5,1), (52747,1)]),
  (4768129, 13, [(2,7), (3,2), (4139,1)]),
  (5066513, 3, [(2,4), (11,2), (2617,1)]),
  (5591653, 2, [(2,2), (3,1), (11,2), (3851,1)]),
  (10981549, 2, [(2,2), (3,3), (101681,1)]),
  (22183543, 6, [(2,1), (3,2), (41,1), (30059,1)]),
  (39475259, 2, [(2,1), (17,1), (1161037,1)]),
  (42383189, 2, [(2,2), (1613,1), (6569,1)])])))) (.branch 148740005326447 (.branch 14591889253 (.branch 1286092673 (.leaf [
  (47956483, 25245547, [(2,1), (3,3), (7,1), (293,1)]),
  (78950519, 7, [(2,1), (39475259,1)]),
  (106698701, 2, [(2,2), (5,2), (1066987,1)]),
  (170414897, 3, [(2,4), (37,1), (287863,1)]),
  (189889241, 3, [(2,3), (5,1), (4747231,1)]),
  (375866927, 5, [(2,1), (41,1), (73,1), (62791,1)]),
  (405330257, 3, [(2,4), (47,1), (539003,1)]),
  (532405033, 5, [(2,3), (3,1), (22183543,1)]),
  (774321551, 640697309, [(2,1), (5,2), (101,1), (107,1)]),
  (793659049, 11, [(2,3), (3,1), (7,1), (13,1), (363397,1)])]) (.leaf [
  (1286092673, 3, [(2,7), (19,1), (528821,1)]),
  (1456877911, 578639476, [(2,1), (3,1), (5,1), (3733,1)]),
  (2385808559, 7, [(2,1), (7,1), (170414897,1)]),
  (2526416609, 3, [(2,5), (78950519,1)]),
  (2526426547, 363289731, [(2,1), (3,1), (7,1), (4079,1)]),
  (4771617119, 11, [(2,1), (2385808559,1)]),
  (6650775379, 3558251301, [(2,1), (3,5), (13,1), (29,1)]),
  (9772540103, 5, [(2,1), (13,1), (375866927,1)]),
  (13287674291, 2, [(2,1), (5,1), (11,2), (10981549,1)]),
  (13578721757, 6026253474, [(2,2), (61,1), (1049,1)])])) (.branch 753316700711 (.leaf [
  (14591889253, 2, [(2,2), (3,2), (405330257,1)]),
  (23310046577, 3, [(2,4), (1456877911,1)]),
  (67205357521, 31, [(2,4), (3,1), (5,1), (7,1), (19,1), (2105431,1)]),
  (96780831941, 2, [(2,2), (5,1), (13,1), (157,1), (2370917,1)]),
  (240026300671, 3, [(2,1), (3,1), (5,1), (13,1), (431,1), (1427963,1)]),
  (266031015161, 3, [(2,3), (5,1), (6650775379,1)]),
  (283426042901, 2, [(2,2), (5,2), (7,1), (11,1), (13,1), (2831429,1)]),
  (321021563567, 5, [(2,1), (11,1), (14591889253,1)]),
  (420978395333, 65434706490, [(2,2), (11,2), (6997,1)]),
  (580684991647, 3, [(2,1), (3,1), (96780831941,1)])]) (.leaf [
  (753316700711, 7, [(2,1), (5,1), (7,1), (37,1), (61,1), (4768129,1)]),
  (943330818641, 658456031387, [(2,4), (5,1), (7,2), (1999,1)]),
  (1303094455367, 962627588504, [(2,1), (11,1), (211,1), (4129,1)]),
  (2798587633859, 2, [(2,1), (7369,1), (189889241,1)]),
  (2973446259977, 3, [(2,3), (17,2), (1286092673,1)]),
  (3484109949883, 2, [(2,1), (3,1), (580684991647,1)]),
  (3889830954599, 2960259534964, [(2,1), (89,1), (151,1), (9013,1)]),
  (14717445395119, 3, [(2,1), (3,1), (251,1), (9772540103,1)]),
  (17840677559863, 3, [(2,1), (3,1), (2973446259977,1)]),
  (22420899259981, 4950911796268, [(2,2), (3,1), (5,1), (13,1), (43,1), (97,1), (523,1)]),
  (123350519168011, 66369510550839, [(2,1), (3,2), (5,1), (19,1), (211,1), (1217,1)])]))) (.branch 36274292963779564747 (.branch 174972161179066217 (.leaf [
  (148740005326447, 3, [(2,1), (3,2), (37,1), (4657,1), (47956483,1)]),
  (189941564317511, 151895485987311, [(2,1), (5,1), (23,1), (113,1), (6833,1)]),
  (323783798692619, 2, [(2,1), (11,1), (14717445395119,1)]),
  (503490160818269, 2, [(2,2), (13,1), (23,1), (420978395333,1)]),
  (507627836413153, 5, [(2,5), (3,1), (7,1), (13,1), (23,1), (2526416609,1)]),
  (3569760127834729, 7, [(2,3), (3,1), (148740005326447,1)]),
  (6093850077132973, 142337047306062, [(2,2), (3,1), (7,2), (11,1), (17,1), (23431,1)]),
  (16111685146184609, 3, [(2,5), (503490160818269,1)]),
  (61260137120447479, 4841597312693505, [(2,1), (3,2), (6547,1), (464767,1)]),
  (92284421354081797, 5, [(2,2), (3,1), (7,3), (22420899259981,1)])]) (.leaf [
  (174972161179066217, 5, [(2,3), (7,1), (9733,1), (321021563567,1)]),
  (231448996681555199, 182609201384207273, [(2,1), (7,1), (13,1), (17,1), (177043,1)]),
  (299859850738117237, 6, [(2,2), (3,1), (7,1), (3569760127834729,1)]),
  (676690776139753579, 3, [(2,1), (3,1), (7,1), (16111685146184609,1)]),
  (846357760475619407, 718127426435043119, [(2,1), (7,2), (263,1), (5066513,1)]),
  (1622804399047406429, 2, [(2,2), (7,1), (179,1), (323783798692619,1)]),
  (3453057183632058439, 6, [(2,1), (3,1), (42383189,1), (13578721757,1)]),
  (3462787631353291907, 6, [(2,1), (7,1), (31,1), (2851,1), (2798587633859,1)]),
  (11934281436538463129, 3, [(2,3), (7,1), (54787,1), (3889830954599,1)]),
  (25567417827869312011, 2, [(2,1), (3,1), (5,1), (7,1), (11,1), (457,1), (1039,1), (23310046577,1)])])) (.branch 165495377293889736968057 (.leaf [
  (36274292963779564747, 3, [(2,1), (3,2), (13,1), (645839,1), (240026300671,1)]),
  (47349418913794898839, 3, [(2,1), (3,2), (7,1), (5591653,1), (67205357521,1)]),
  (172525062518981146367, 7, [(2,1), (7,1), (64879,1), (189941564317511,1)]),
  (220413973359370029443, 2, [(2,1), (7,1), (257,1), (61260137120447479,1)]),
  (3181320631663725595199, 2078162932039400101649, [(2,1), (7,1), (11,1), (103,1), (1193,1), (304039,1)]),
  (11049809555550289917611, 7117849961944516413724, [(2,1), (5,1), (7,1), (47,1), (857,1), (271967,1)]),
  (23334829282886675868539, 2, [(2,1), (7,1), (31,1), (401,1), (1087,1), (123350519168011,1)]),
  (44742981198771296019251, 6, [(2,1), (5,3), (7,1), (25567417827869312011,1)]),
  (77908222259409652367839, 7, [(2,1), (3,1), (7,1), (532405033,1), (3484109949883,1)]),
  (85046653662706678856167, 81788869951281941459792, [(2,1), (3,2), (11,1), (29,1), (28591,1), (56611,1)])]) (.leaf [
  (165495377293889736968057, 156661719034718620098950, [(2,3), (7,2), (13,1), (857,1), (106698701,1)]),
  (216529802171460568932023, 141107386849913080070998, [(2,1), (7,1), (37,1), (197,1), (774321551,1)]),
  (359445627034411424877641, 3, [(2,3), (5,1), (12809,1), (39323,1), (17840677559863,1)]),
  (718891254068822849755283, 2, [(2,1), (359445627034411424877641,1)]),
  (1218702090937019091023909, 2, [(2,2), (7,2), (4771617119,1), (1303094455367,1)]),
  (3809816441399840126247917, 2, [(2,2), (7,1), (11,2), (31,1), (36274292963779564747,1)]),
  (10064477556963519896573963, 2, [(2,1), (7,1), (718891254068822849755283,1)]),
  (34116915100963036720980911, 11, [(2,1), (5,1), (7,1), (11,1), (41,1), (1597,1), (676690776139753579,1)]),
  (39731642533565230716107459, 2, [(2,1), (7,1), (13,1), (191,1), (331,1), (3453057183632058439,1)]),
  (367013203901459231982152351, 49206865559779877045235242, [(2,1), (5,2), (7,1), (73,1), (2526426547,1)]),
  (559606981100609946873578861, 10, [(2,2), (5,1), (7,1), (47,1), (85046653662706678856167,1)])])))))

@[expose] def gapPairData (u e : ℕ) : ℕ × ℕ :=
  if e = 4 then
    if u = 5795693 then (13287674291, 84912688463091311)
    else if u = 5797919 then (943330818641, 1197911203742321)
    else if u = 5803907 then (753316700711, 1506274966653791)
    else if u = 5805377 then (283426042901, 4007578457352881)
    else if u = 5805623 then (266031015161, 70005681944141)
    else (0, 0)
  else if e = 6 then
    if u = 5794133 then (77908222259409652367839, 0)
    else if u = 5794889 then (1622804399047406429, 23334829282886675868539)
    else if u = 5794907 then (846357760475619407, 44742981198771296019251)
    else if u = 5795369 then (174972161179066217, 216529802171460568932023)
    else if u = 5796233 then (559606981100609946873578861, 0)
    else if u = 5796353 then (507627836413153, 0)
    else if u = 5796377 then (10064477556963519896573963, 0)
    else if u = 5796821 then (299859850738117237, 0)
    else if u = 5796977 then (1218702090937019091023909, 0)
    else if u = 5797019 then (39731642533565230716107459, 0)
    else if u = 5797409 then (11934281436538463129, 3181320631663725595199)
    else if u = 5798279 then (34116915100963036720980911, 0)
    else if u = 5798939 then (172525062518981146367, 220413973359370029443)
    else if u = 5799509 then (793659049, 0)
    else if u = 5799803 then (3809816441399840126247917, 0)
    else if u = 5801273 then (92284421354081797, 0)
    else if u = 5801843 then (47349418913794898839, 0)
    else if u = 5803697 then (367013203901459231982152351, 0)
    else if u = 5804927 then (3462787631353291907, 11049809555550289917611)
    else if u = 5805287 then (6093850077132973, 0)
    else if u = 5805953 then (231448996681555199, 165495377293889736968057)
    else (0, 0)
  else (0, 0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem extra_primes : gapPairPrimeTable.bank.Certified :=
  gapPairPrimeTable.certified_of_check (by decide +kernel)

@[expose] def gapPairIsPrime (q : ℕ) : Bool :=
  gapFloorPrimeBit q || gapPairPrimeTable.bank.contains q

private theorem pair_prime {q : ℕ} (h : gapPairIsPrime q = true) : q.Prime := by
  simp only [gapPairIsPrime, Bool.or_eq_true] at h
  rcases h with h | h
  · unfold gapFloorPrimeBit at h
    split at h
    · exact of_decide_eq_true h
    · exact gapFloorPrimeTable.bank.prime_of_contains primes_certified h
  · exact gapPairPrimeTable.bank.prime_of_contains extra_primes h

/-- A direct extra witness or two distinct outputs forced to x and y. -/
@[expose] def gapPairPass (u e Y : ℕ) : Bool :=
  let a := (gapPairData u e).1
  let b := (gapPairData u e).2
  let v := ∑ i ∈ range (e+1), u^i
  (gapPairIsPrime a && decide (a ∣ v ∧ ¬a ∣ 13*61^3 ∧ a ∉ ({131,21491,29,251,5231,u} : Finset ℕ) ∧
    (a % 3 = 1 ∨ a < 5000000000 ∨ Y ≤ a ∧ a ≤ 10^85))) ||
  (gapPairIsPrime a && gapPairIsPrime b && decide (a ∣ v ∧ b ∣ v ∧ 5806242 < a ∧ a < b ∧ b < 10^85 ∧
    (25000000000 ≤ a ∨ (5795693 ≤ u ∧ 13287674291 ≤ a ∧ 70005681944141 ≤ b))))

private theorem pair_index_impossible :
    primeAbundancyLimit 131 * (primeAbundancyLimit 21491 * (primeAbundancyLimit 29 *
    (primeAbundancyLimit 251 * (primeAbundancyLimit 5231 * (primeAbundancyLimit 5795693 *
    (primeAbundancyLimit 13287674291 * (primeAbundancyLimit 70005681944141 *
     primeAbundancyLimit (10^85)))))))) < (2950753/2815321 : ℚ) := by decide +kernel

private theorem pass_excludes {t u x y p e Y : ℕ} (ht : t ≠ 0) (h : ResidualBalance t)
    (hs : ∀ q ∈ t.primeFactors, q%3=2) (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5794131 ≤ u) (hu' : u ≤ 5806242) (hx : 5000000000 ≤ x) (hx' : x < 25000000000)
    (hxy : x < y) (hy : y < Y) (hmax : Y ≤ 10^24) (hp : 10^85 < p)
    (hc : gapPairPass u e Y = true) : t.factorization u ≠ e := by
  intro he
  have hum : u ∈ t.primeFactors := by simp [hsupp]
  have force {q : ℕ} (hq : q.Prime) (hn : ¬q ∣ 13*61^3) (hd : q ∣ ∑ i ∈ range (e+1), u^i) : q ∈ t.primeFactors := by
    have hpart : q ∣ sigma 1 (u^t.factorization u) := by
      rw [he,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hum)]; exact hd
    have hsigma : q ∣ sigma 1 t := hpart.trans (by
      rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht]
      exact dvd_prod_of_mem _ hum)
    exact Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hsigma (131*21491))).resolve_left hn,ht⟩
  simp only [gapPairPass,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  generalize (gapPairData u e).1 = a at hc
  generalize (gapPairData u e).2 = b at hc
  rcases hc with hc | hc
  · obtain ⟨pa,da,hn,hsmall,hbad⟩ := hc
    have hm := force (pair_prime pa) hn da
    have hres := hs a hm
    rw [hsupp] at hm; simp only [mem_insert,mem_singleton] at hm hsmall; omega
  · obtain ⟨⟨pa,pb⟩,da,db,large,hab,hbp,hbad⟩ := hc
    have output {q : ℕ} (hq : q.Prime) (hsize : 5806242 < q) (hqp : q < p)
        (hd : q ∣ ∑ i ∈ range (e+1), u^i) : q = x ∨ q = y := by
      have hn : ¬q ∣ 13*61^3 := fun hh => by have := Nat.le_of_dvd (by decide +kernel) hh; omega
      have hm := force hq hn hd
      rw [hsupp] at hm; simp only [mem_insert,mem_singleton] at hm; omega
    have fa := output (pair_prime pa) large (by omega) da
    have fb := output (pair_prime pb) (by omega) (by omega) db
    have hax : a = x := by rcases fa with h1 | h1 <;> rcases fb with h2 | h2 <;> omega
    have hby : b = y := by rcases fa with h1 | h1 <;> rcases fb with h2 | h2 <;> omega
    rcases hbad with hbad | ⟨hui,ha,hb⟩
    · omega
    have hyp : y < p := hy.trans_le (hmax.trans ((by decide +kernel : 10^24 ≤ 10^85).trans hp.le))
    have ix := prefix_index_product ht h hsupp (by omega) (by omega) (by omega) (by omega) hxy hyp
    have up {z cut : ℕ} (hz : 1 < cut) (hcut : cut ≤ z) :
        1 ≤ componentAbundancy z (t.factorization z) ∧
        componentAbundancy z (t.factorization z) ≤ primeAbundancyLimit cut :=
      ⟨one_le_componentAbundancy _ _,prefix_index_upper hz hcut⟩
    have bound := prefix_product_bound (up (by decide) (le_refl 131))
      (prefix_product_bound (up (by decide) (le_refl 21491))
      (prefix_product_bound (up (by decide) (le_refl 29))
      (prefix_product_bound (up (by decide) (le_refl 251))
      (prefix_product_bound (up (by decide) (le_refl 5231))
      (prefix_product_bound (up (by decide) hui)
      (prefix_product_bound (up (by decide) (by omega : 13287674291 ≤ x))
      (prefix_product_bound (up (by decide) (by omega : 70005681944141 ≤ y))
        (up (by decide +kernel) hp.le))))))))
    exact (not_lt_of_ge (ix.symm.trans_le bound.2)) pair_index_impossible

/-- Enhanced fourth-prime bound with the supplied strict y ceiling. -/
@[expose] def gapPairFourthFloorAt (u Y : ℕ) : ℕ :=
  if gapFloorCheckedOutput u 4 (gapFloorWitnesses u).1 Y || gapPairPass u 4 Y then
    if gapFloorCheckedOutput u 6 (gapFloorWitnesses u).2 Y || gapPairPass u 6 Y then 10 else 6
  else 4

/-- Enhanced fourth-prime bound at the uniform ceiling. -/
@[expose] def gapPairFourthFloor (u : ℕ) : ℕ := gapPairFourthFloorAt u (10^24)

/-- Divisor pairs strengthen the floor, while retaining all single-witness rows. -/
theorem prefix_gap_pair_floor_at {t u x y p Y : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5794131 ≤ u) (hu' : u ≤ 5806242) (hx : 5000000000 ≤ x) (hx' : x < 25000000000)
    (hxy : x < y) (hy : y < Y) (hmax : Y ≤ 10^24) (hp : 10^85 < p) :
    gapPairFourthFloorAt u Y ≤ t.factorization u := by
  have hum : u ∈ t.primeFactors := by simp [hsupp]
  have z := admissible_exponent ht hsq h hs hum
  have bad {e q : ℕ} (w : (gapFloorCheckedOutput u e q Y || gapPairPass u e Y) = true) : t.factorization u ≠ e := by
    simp only [Bool.or_eq_true] at w
    rcases w with w | w
    · exact output_excludes ht h hs hsupp hu hu' hx hxy hy hp hum w
    · exact pass_excludes ht h hs hsupp hu hu' hx hx' hxy hy hmax hp w
  unfold gapPairFourthFloorAt
  split
  · rename_i h4
    have b4 := bad h4
    split
    · rename_i h6
      have b6 := bad h6
      omega
    · omega
  · exact z.1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem all_pair_rows_pass :
    (prefixCandidates.filter fun u => gapPairFourthFloor u ≠ 10) = ∅ := by decide +kernel

/-- Every admissible fourth prime in the recurring window passes both tests. -/
theorem gapPairFourthFloor_eq_ten {u : ℕ} (hu : u ∈ prefixCandidates) :
    gapPairFourthFloor u = 10 := by
  by_contra hn
  have hm : u ∈ prefixCandidates.filter (fun v => gapPairFourthFloor v ≠ 10) :=
    Finset.mem_filter.mpr ⟨hu, hn⟩
  rw [all_pair_rows_pass] at hm
  exact Finset.notMem_empty u hm

/-- All 394 fourth-prime exponents are at least ten. -/
theorem prefix_gap_fourth_ten {t u x y p : ℕ} (ht : t ≠ 0) (hsq : IsSquare t)
    (h : ResidualBalance t) (hs : ∀ q ∈ t.primeFactors, q%3=2)
    (hsupp : t.primeFactors={131,21491,29,251,5231,u,x,y,p})
    (hu : 5794131 ≤ u) (hu' : u ≤ 5806242) (hx : 5000000000 ≤ x) (hx' : x < 25000000000)
    (hxy : x < y) (hy : y < 10^24) (hp : 10^85 < p) : 10 ≤ t.factorization u := by
  have hum : u ∈ t.primeFactors := by simp [hsupp]
  have hup := Nat.prime_of_mem_primeFactors hum
  have h3 := hs u hum
  have h2 := Nat.odd_iff.mp (hup.odd_of_ne_two (by omega))
  have huC := mem_prefixCandidates_iff.mpr ⟨hu, hu', hup, by omega⟩
  have bound : gapPairFourthFloor u ≤ t.factorization u :=
    prefix_gap_pair_floor_at ht hsq h hs hsupp hu hu' hx hx' hxy hy le_rfl hp
  rwa [gapPairFourthFloor_eq_ten huC] at bound

end OddPerfect.FiveThirds
