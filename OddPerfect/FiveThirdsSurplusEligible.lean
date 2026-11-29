module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Finite cover for the ordinary square inputs through 51239

BRANCH_MAP: ROOT. Closure argument: Exclude all candidates with fewer than
1,255 distinct prime divisors and all with k−2v≤570, including every
exponent E≤571, without a bound on the supplier. Each of the small interval
checks is exact. The cover only needs to contain the eligible inputs.
-/

public section
namespace OddPerfect.FiveThirds
open Finset

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def inputPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,
    59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,
    137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,
    227]
private def outputPrimes : List ℕ := [7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,
    157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,
    349,367,373,379,397,409,421,433,439,457,463,487,499,523,541,547,
    571,577,601,607,613,619,631,643,661,673,691,709,727,733,739,751,
    757,769,787,811,823,829,853,859,877,883,907,919,937,967,991,997]
private def inputMask : ℕ := 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110
private def outputMask : ℕ := 147118683640373080806704993149200992260614229820162922676842771778528738145764427842605922112032108146723821817208628312561039914920114144802200461604016842067227537361814303528346213974611640237742061

private theorem mask_values : inputMask=inputPrimes.prod ∧ outputMask=outputPrimes.prod := by decide +kernel
private theorem input_values : ∀r∈inputPrimes, 0<r ∧ r≤1000 := by
  have all : inputPrimes.all (fun r => decide (0<r ∧ r≤1000))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp all r hr)
private theorem output_values : ∀r∈outputPrimes, 0<r ∧ r≤1000 ∧ r.Coprime 30 := by
  have all : outputPrimes.all (fun r => decide (0<r ∧ r≤1000 ∧ r.Coprime 30))=true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp all r hr)

private def keepInput (x : ℕ) : Bool :=
  Nat.gcd x inputMask == 1 && Nat.gcd (x^2+x+1) outputMask == 1

private theorem eligible_kept {x : ℕ} (hp : x.Prime) (lo : 1000<x)
    (allowed : ∀r : ℕ, r.Prime → 7≤r → r≤1000 → ¬r∣x^2+x+1) : keepInput x=true := by
  have input : x.Coprime inputMask := by
    rw [mask_values.1,Nat.coprime_list_prod_right_iff]
    intro r hr
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (input_values r hr).1 (by have := (input_values r hr).2; omega))
  have output : (x^2+x+1).Coprime outputMask := by
    rw [mask_values.2,Nat.coprime_list_prod_right_iff]
    intro r hr
    obtain ⟨pos,upper,clear⟩ := output_values r hr
    by_contra shared
    obtain ⟨q,qp,hq,qr⟩ := Nat.Prime.not_coprime_iff_dvd.mp shared
    have low : 7≤q := by
      by_contra! short
      have tiny : ∀ a : Fin 7, a.val.Prime → a.val∣30 := by decide +kernel
      have div30 : q∣30 := tiny ⟨q,short⟩ qp
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,qp,qr,div30⟩) clear
    exact allowed q qp low ((Nat.le_of_dvd pos qr).trans upper) hq
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr input,beq_iff_eq.mpr output⟩

private def filteredBlock (i : ℕ) : List ℕ :=
  (List.range' (1001+1000*i) (if i=50 then 239 else 1000)).filter keepInput
private def part0 : List ℕ := [1021,1039,1051,1063,1091,1093,1097,1163,1181,1193,1217,1373,1427,1447,1483,1487,
    1559,1583,1609,1657,1669,1709,1723,1753,1811,1847,1861,1879,1931,1973,1993]

private def part1 : List ℕ := [2029,2129,2203,2273,2309,2339,2351,2411,2437,2539,2663,2677,2719,2729,2789,2803,
    2833,2903,2927,2953,2957,2969]

private def part2 : List ℕ := [3011,3041,3079,3121,3137,3169,3221,3251,3323,3391,3407,3449,3457,3491,3547,3557,
    3613,3631,3671,3709,3739,3767,3793,3797,3823,3881,3907,3947,3967,3989]

private def part3 : List ℕ := [4021,4051,4129,4157,4201,4217,4219,4243,4259,4261,4297,4327,4357,4409,4441,4493,
    4513,4549,4597,4621,4639,4721,4733,4751,4759,4789,4801,4817,4877,4889,4957,4973,
    4999]

private def part4 : List ℕ := [5003,5039,5087,5113,5167,5197,5279,5323,5347,5351,5431,5477,5501,5519,5557,5563,
    5641,5689,5701,5717,5839,5851,5867,5923]

private def part5 : List ℕ := [6037,6047,6079,6121,6151,6173,6221,6229,6247,6299,6361,6389,6397,6481,6551,6569,
    6571,6599,6637,6653,6679,6709,6719,6761,6779,6791,6793,6833,6917,6991]

private def part6 : List ℕ := [7013,7027,7103,7229,7243,7253,7349,7351,7411,7477,7547,7591,7603,7643,7841,7883,
    7901,7927,7951,7993]

private def part7 : List ℕ := [8009,8053,8093,8161,8179,8191,8231,8237,8263,8273,8293,8317,8363,8387,8501,8527,
    8539,8543,8627,8629,8669,8681,8707,8737,8741,8753,8807,8837,8839,8893,8923,8963]

private def part8 : List ℕ := [9049,9059,9157,9199,9323,9439,9479,9497,9521,9533,9547,9619,9679,9689,9719,9743,
    9749,9787,9791,9803,9817,9833,9859,9871,9973]

private def part9 : List ℕ := [10067,10093,10099,10151,10163,10177,10223,10289,10303,10321,10391,10463,10477,10501,10589,10601,
    10631,10667,10711,10729,10771,10781,10853,10909]

private def part10 : List ℕ := [11003,11047,11161,11171,11213,11243,11257,11299,11317,11383,11437,11467,11497,11549,11551,11593,
    11621,11717,11719,11777,11789,11927,11933,11941,11959,11987]

private def part11 : List ℕ := [12011,12043,12113,12143,12227,12241,12251,12269,12277,12391,12409,12473,12517,12577,12601,12641,
    12647,12659,12739,12781,12799,12809,12829,12941,12967]

private def part12 : List ℕ := [13049,13063,13093,13103,13109,13163,13177,13229,13249,13259,13291,13313,13331,13411,13469,13487,
    13499,13553,13567,13597,13613,13669,13681,13693,13709,13751,13781,13807,13873,13879,13903,13907,
    13931,13963,13999]

private def part13 : List ℕ := [14057,14083,14087,14159,14281,14369,14423,14437,14449,14461,14479,14503,14519,14549,14593,14629,
    14731,14741,14747,14759,14783,14813,14867,14923,14929,14939,14951]

private def part14 : List ℕ := [15077,15107,15121,15137,15139,15149,15289,15377,15391,15413,15461,15527,15569,15641,15643,15679,
    15683,15737,15797,15881,15923,15991]

private def part15 : List ℕ := [16007,16033,16057,16073,16087,16091,16229,16267,16301,16339,16381,16411,16421,16451,16453,16477,
    16481,16547,16553,16607,16619,16633,16661,16673,16691,16729,16759,16829,16843,16901]

private def part16 : List ℕ := [17011,17027,17029,17053,17099,17123,17167,17191,17207,17321,17333,17359,17387,17389,17393,17401,
    17431,17443,17477,17519,17569,17573,17597,17599,17627,17713,17783,17837,17863,17911,17977]

private def part17 : List ℕ := [18089,18149,18217,18257,18269,18301,18353,18401,18427,18451,18457,18731,18773,18787,18899,18919,
    18947,18959]

private def part18 : List ℕ := [19013,19031,19181,19211,19237,19309,19319,19381,19403,19423,19433,19507,19531,19603,19661,19697,
    19699,19739,19753,19801,19853,19913,19949,19979,19991]

private def part19 : List ℕ := [20047,20063,20123,20149,20161,20219,20233,20287,20327,20357,20359,20369,20389,20399,20441,20483,
    20611,20639,20707,20747,20789,20849,20921,20929,20963]

private def part20 : List ℕ := [21019,21061,21143,21157,21169,21187,21283,21313,21341,21379,21419,21467,21517,21559,21577,21617,
    21647,21649,21673,21727,21757,21773,21799,21841,21881,21943,21997]

private def part21 : List ℕ := [22067,22079,22093,22111,22153,22277,22349,22391,22433,22501,22567,22637,22639,22643,22651,22721,
    22741,22751,22853,22877,22907,22937,22973]

private def part22 : List ℕ := [23017,23021,23029,23057,23099,23159,23189,23203,23297,23311,23369,23563,23581,23603,23687,23827,
    23831,23869,23873,23887,23899,23911,23917,23971]

private def part23 : List ℕ := [24029,24083,24107,24109,24151,24181,24223,24239,24281,24337,24359,24379,24419,24499,24533,24571,
    24659,24767,24799,24841,24877,24907,24919,24979]

private def part24 : List ℕ := [25031,25037,25117,25147,25189,25219,25261,25343,25409,25439,25453,25469,25523,25537,25579,25583,
    25609,25747,25759,25819,25903,25919,25933,25943,25969,25997]

private def part25 : List ℕ := [26017,26053,26083,26141,26153,26171,26183,26209,26249,26267,26339,26449,26489,26501,26669,26699,
    26701,26713,26717,26729,26879,26921,26951,26981]

private def part26 : List ℕ := [27011,27103,27107,27109,27191,27259,27271,27299,27431,27457,27509,27527,27541,27551,27581,27653,
    27697,27733,27737,27791,27809,27817,27847,27851,27917,27947]

private def part27 : List ℕ := [28001,28027,28087,28211,28307,28309,28409,28411,28433,28477,28493,28517,28547,28559,28573,28619,
    28643,28703,28729,28771,28789,28871,28901]

private def part28 : List ℕ := [29009,29023,29027,29137,29167,29179,29221,29231,29287,29303,29333,29399,29429,29531,29581,29587,
    29611,29671,29683,29741,29819,29863,29881]

private def part29 : List ℕ := [30047,30071,30113,30161,30197,30203,30211,30253,30271,30341,30427,30491,30577,30593,30649,30661,
    30703,30763,30803,30817,30859,30869,30971]

private def part30 : List ℕ := [31013,31051,31081,31121,31139,31153,31223,31249,31277,31321,31337,31379,31477,31531,31601,31643,
    31751,31771,31799,31907,31981,31991]

private def part31 : List ℕ := [32051,32077,32173,32233,32261,32303,32341,32359,32371,32411,32441,32443,32467,32507,32537,32563,
    32609,32647,32693,32749,32833,32917,32933,32969,32983,32999]

private def part32 : List ℕ := [33013,33053,33083,33151,33311,33377,33391,33479,33493,33577,33587,33703,33739,33769,33773,33811,
    33851,33871,33911,33923,33937,33967,33997]

private def part33 : List ℕ := [34033,34039,34123,34159,34217,34261,34273,34313,34319,34327,34361,34403,34469,34471,34483,34487,
    34543,34607,34613,34649,34747,34763,34847,34949,34961]

private def part34 : List ℕ := [35059,35089,35111,35141,35153,35281,35327,35353,35381,35437,35449,35507,35533,35729,35747,35771,
    35839,35869,35897,35899,35983,35999]

private def part35 : List ℕ := [36007,36191,36293,36319,36389,36433,36497,36527,36541,36571,36583,36587,36671,36697,36713,36739,
    36749,36781,36809,36821,36847,36919]

private def part36 : List ℕ := [37049,37087,37159,37217,37243,37253,37273,37337,37409,37463,37483,37493,37537,37561,37591,37619,
    37633,37649,37663,37693,37799,37831,37871,37967,37997]

private def part37 : List ℕ := [38039,38069,38113,38149,38153,38167,38237,38261,38317,38351,38393,38459,38557,38603,38611,38669,
    38737,38783,38851,38933,38953,38993]

private def part38 : List ℕ := [39019,39079,39103,39161,39163,39199,39229,39233,39241,39301,39359,39371,39383,39439,39509,39511,
    39761,39791,39821,39847,39857,39863,39901,39929]

private def part39 : List ℕ := [40013,40031,40087,40099,40111,40129,40351,40423,40507,40529,40531,40577,40841,40853,40867,40897,
    40939]

private def part40 : List ℕ := [41023,41077,41081,41149,41177,41179,41201,41231,41233,41257,41411,41513,41539,41593,41597,41611,
    41641,41777,41809,41851,41879,41903,41957]

private def part41 : List ℕ := [42013,42043,42089,42101,42131,42139,42157,42197,42223,42257,42281,42283,42293,42299,42307,42323,
    42349,42397,42407,42451,42509,42577,42677,42787,42797,42829,42839,42853,42899,42901,42923,42937,
    42943,42953]

private def part42 : List ℕ := [43063,43093,43133,43223,43237,43291,43321,43399,43573,43609,43613,43627,43867,43889,43987]

private def part43 : List ℕ := [44017,44029,44119,44171,44269,44351,44371,44507,44519,44533,44563,44617,44621,44633,44687,44701,
    44777,44819,44843,44887]

private def part44 : List ℕ := [45013,45121,45127,45137,45179,45233,45281,45289,45293,45317,45337,45361,45377,45403,45433,45491,
    45541,45667,45673,45697,45751,45757,45767,45863,45979,45989]

private def part45 : List ℕ := [46021,46073,46093,46103,46147,46171,46199,46229,46271,46399,46411,46441,46451,46457,46511,46591,
    46619,46663,46703,46723,46807,46817,46819,46901,46957,46997]

private def part46 : List ℕ := [47041,47057,47123,47129,47137,47143,47221,47309,47353,47363,47389,47417,47419,47501,47533,47543,
    47657,47699,47711,47717,47743,47857,47881,47939,47977]

private def part47 : List ℕ := [48049,48079,48091,48121,48131,48193,48247,48299,48313,48383,48397,48487,48539,48541,48611,48767,
    48781,48809,48817,48823,48859,48973]

private def part48 : List ℕ := [49033,49043,49139,49211,49307,49363,49367,49391,49433,49451,49463,49523,49537,49547,49603,49633,
    49727,49783,49801,49831,49927,49937,49957,49999]

private def part49 : List ℕ := [50051,50077,50093,50123,50177,50231,50263,50291,50321,50333,50363,50387,50461,50497,50503,50539,
    50543,50587,50671,50707,50767,50821,50849,50923]

private def part50 : List ℕ := [51001,51059,51061,51157,51199,51239]

private def blocks : List (List ℕ) := [part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15,
    part16,part17,part18,part19,part20,part21,part22,part23,part24,part25,part26,part27,part28,part29,part30,part31,
    part32,part33,part34,part35,part36,part37,part38,part39,part40,part41,part42,part43,part44,part45,part46,part47,
    part48,part49,part50]

/-- Increasing list of inputs surviving the two divisor tests through 51239. -/
def sieveIndexList : List ℕ := blocks.flatten

set_option maxRecDepth 20000 in
private theorem prefix_nodup : sieveIndexList.Nodup :=
  (List.isChain_iff_pairwise.mp (by decide +kernel : sieveIndexList.IsChain (·<·))).nodup

def sieveIndexPrefix : Finset ℕ := ⟨(sieveIndexList : Multiset ℕ),prefix_nodup⟩

def sieveIndexPrefix_short : Finset ℕ := sieveIndexPrefix.filter (·≤47699)
private theorem valid0 : filteredBlock 0=part0 := by decide +kernel
private theorem valid1 : filteredBlock 1=part1 := by decide +kernel
private theorem valid2 : filteredBlock 2=part2 := by decide +kernel
private theorem valid3 : filteredBlock 3=part3 := by decide +kernel
private theorem valid4 : filteredBlock 4=part4 := by decide +kernel
private theorem valid5 : filteredBlock 5=part5 := by decide +kernel
private theorem valid6 : filteredBlock 6=part6 := by decide +kernel
private theorem valid7 : filteredBlock 7=part7 := by decide +kernel
private theorem valid8 : filteredBlock 8=part8 := by decide +kernel
private theorem valid9 : filteredBlock 9=part9 := by decide +kernel
private theorem valid10 : filteredBlock 10=part10 := by decide +kernel
private theorem valid11 : filteredBlock 11=part11 := by decide +kernel
private theorem valid12 : filteredBlock 12=part12 := by decide +kernel
private theorem valid13 : filteredBlock 13=part13 := by decide +kernel
private theorem valid14 : filteredBlock 14=part14 := by decide +kernel
private theorem valid15 : filteredBlock 15=part15 := by decide +kernel
private theorem valid16 : filteredBlock 16=part16 := by decide +kernel
private theorem valid17 : filteredBlock 17=part17 := by decide +kernel
private theorem valid18 : filteredBlock 18=part18 := by decide +kernel
private theorem valid19 : filteredBlock 19=part19 := by decide +kernel
private theorem valid20 : filteredBlock 20=part20 := by decide +kernel
private theorem valid21 : filteredBlock 21=part21 := by decide +kernel
private theorem valid22 : filteredBlock 22=part22 := by decide +kernel
private theorem valid23 : filteredBlock 23=part23 := by decide +kernel
private theorem valid24 : filteredBlock 24=part24 := by decide +kernel
private theorem valid25 : filteredBlock 25=part25 := by decide +kernel
private theorem valid26 : filteredBlock 26=part26 := by decide +kernel
private theorem valid27 : filteredBlock 27=part27 := by decide +kernel
private theorem valid28 : filteredBlock 28=part28 := by decide +kernel
private theorem valid29 : filteredBlock 29=part29 := by decide +kernel
private theorem valid30 : filteredBlock 30=part30 := by decide +kernel
private theorem valid31 : filteredBlock 31=part31 := by decide +kernel
private theorem valid32 : filteredBlock 32=part32 := by decide +kernel
private theorem valid33 : filteredBlock 33=part33 := by decide +kernel
private theorem valid34 : filteredBlock 34=part34 := by decide +kernel
private theorem valid35 : filteredBlock 35=part35 := by decide +kernel
private theorem valid36 : filteredBlock 36=part36 := by decide +kernel
private theorem valid37 : filteredBlock 37=part37 := by decide +kernel
private theorem valid38 : filteredBlock 38=part38 := by decide +kernel
private theorem valid39 : filteredBlock 39=part39 := by decide +kernel
private theorem valid40 : filteredBlock 40=part40 := by decide +kernel
private theorem valid41 : filteredBlock 41=part41 := by decide +kernel
private theorem valid42 : filteredBlock 42=part42 := by decide +kernel
private theorem valid43 : filteredBlock 43=part43 := by decide +kernel
private theorem valid44 : filteredBlock 44=part44 := by decide +kernel
private theorem valid45 : filteredBlock 45=part45 := by decide +kernel
private theorem valid46 : filteredBlock 46=part46 := by decide +kernel
private theorem valid47 : filteredBlock 47=part47 := by decide +kernel
private theorem valid48 : filteredBlock 48=part48 := by decide +kernel
private theorem valid49 : filteredBlock 49=part49 := by decide +kernel
private theorem valid50 : filteredBlock 50=part50 := by decide +kernel

private theorem block_valid (i : ℕ) (hi : i<51) : filteredBlock i=blocks[i]! := by
  match i with
  | 0 => exact valid0
  | 1 => exact valid1
  | 2 => exact valid2
  | 3 => exact valid3
  | 4 => exact valid4
  | 5 => exact valid5
  | 6 => exact valid6
  | 7 => exact valid7
  | 8 => exact valid8
  | 9 => exact valid9
  | 10 => exact valid10
  | 11 => exact valid11
  | 12 => exact valid12
  | 13 => exact valid13
  | 14 => exact valid14
  | 15 => exact valid15
  | 16 => exact valid16
  | 17 => exact valid17
  | 18 => exact valid18
  | 19 => exact valid19
  | 20 => exact valid20
  | 21 => exact valid21
  | 22 => exact valid22
  | 23 => exact valid23
  | 24 => exact valid24
  | 25 => exact valid25
  | 26 => exact valid26
  | 27 => exact valid27
  | 28 => exact valid28
  | 29 => exact valid29
  | 30 => exact valid30
  | 31 => exact valid31
  | 32 => exact valid32
  | 33 => exact valid33
  | 34 => exact valid34
  | 35 => exact valid35
  | 36 => exact valid36
  | 37 => exact valid37
  | 38 => exact valid38
  | 39 => exact valid39
  | 40 => exact valid40
  | 41 => exact valid41
  | 42 => exact valid42
  | 43 => exact valid43
  | 44 => exact valid44
  | 45 => exact valid45
  | 46 => exact valid46
  | 47 => exact valid47
  | 48 => exact valid48
  | 49 => exact valid49
  | 50 => exact valid50
  | n+51 => omega

/-- Every eligible prime in the certified interval occurs in the prefix. -/
theorem sieveIndexPrefix_mem {x : ℕ} (hp : x.Prime) (lo : 1000<x) (hi : x≤51239)
    (allowed : ∀r : ℕ, r.Prime → 7≤r → r≤1000 → ¬r∣x^2+x+1) : x∈sieveIndexPrefix := by
  let i := (x-1001)/1000
  have bd : i<51 := by dsimp [i]; omega
  have belongs : x∈filteredBlock i := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'.mpr ⟨x-(1001+1000*i),?_,?_⟩,eligible_kept hp lo allowed⟩
    · dsimp [i]
      split <;> omega
    · dsimp [i]; omega
  rw [block_valid i bd] at belongs
  have inside : i<blocks.length := by simpa only [show blocks.length=51 by decide] using bd
  have same : blocks[i]! = (blocks[i]'inside) := getElem!_pos blocks i inside
  rw [same] at belongs
  change x∈sieveIndexList
  exact List.mem_flatten.mpr ⟨_,List.getElem_mem inside,belongs⟩

end OddPerfect.FiveThirds
