module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime
import all OddPerfect.FiveThirdsSmallRowCover

/-!
# Certified factor witnesses for the prime exponent-length sieve

BRANCH_MAP: A1. Closure: each row rules out its prime index at base 61
by forcing an actual prime congruent to one modulo three. The small rows
come from trial primes at most two million. Twelve more witnesses come
from Brent's published factor archive (see the bounded-length replay).
A further 166 indices have a factor in the search through one billion.
-/

public section
namespace OddPerfect.FiveThirds.PrimeLengthSieve
open Mathlib.Tactic.Primality

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

@[expose] def smallRows : List (ℕ × ℕ) := [
  (269,506797), (347,6247), (719,125107), (773,9277), (797,4783),
  (827,1235539), (929,1131523), (947,28411), (1061,197347), (1151,6907),
  (1289,904879), (1301,288823), (1361,16333), (1451,8707), (1481,88861),
  (1523,1251907), (1553,9319), (1607,9643), (1619,184567), (1721,175543),
  (1787,10723), (1823,120319), (1847,11083), (1907,11443), (1931,139033),
  (2099,25189), (2141,25693), (2153,581311), (2333,1287817), (2339,28069),
  (2357,14143), (2381,285721), (2411,28933), (2423,29077), (2477,44587),
  (2753,33037), (2789,368149), (2843,153523), (2903,17419), (2939,123439),
  (2957,1596781), (2963,515563), (3137,94111), (3203,19219), (3359,443389),
  (3539,63703), (3623,673879), (3677,22063), (3767,113011), (3917,1433623),
  (3929,306463), (3989,47869), (4001,168043), (4013,698263), (4073,757579),
  (4127,24763), (4211,151597), (4253,178627), (4349,182659), (4391,26347),
  (4649,892609), (4817,578041), (4871,438391), (4919,59029), (4937,296221),
  (5003,810487), (5009,961729), (5297,667423), (5501,528097), (5519,496711),
  (5531,66373), (5657,441247), (5693,34159), (5843,385639), (5903,35419),
  (6047,1015897), (6101,109819), (6263,37579), (6449,1741231), (6491,77893),
  (6737,242533), (6899,124183), (6947,1250461), (6971,460087), (7103,85237),
  (7109,810427), (7121,42727), (7127,128287), (7193,949477), (7307,482263),
  (7451,89413), (7481,44887), (7499,764899), (7523,45139), (7541,45247),
  (7703,46219), (7883,94597), (7937,142867), (8543,205033), (8693,260791),
  (8741,367123), (9173,385267), (9203,55219), (9323,223753), (9461,170299),
  (9479,113749), (9497,56983), (9539,1888723), (9623,1270237), (9791,1879873),
  (9803,235273), (10037,541999), (10223,368029), (10247,61483), (10529,821263),
  (10601,63607), (10667,704023), (10973,65839), (11057,66343), (11087,199567),
  (11423,68539), (11579,277897), (11777,70663), (11789,990277), (11801,354031),
  (11813,70879), (11903,71419), (11981,790747), (12101,508243), (12143,72859),
  (12161,1970083), (12413,1042693), (12437,74623), (12503,1050253), (12647,75883),
  (12713,1983229), (12953,77719), (13043,782581), (13121,787261), (13229,158749),
  (13259,954649), (13457,242227), (13721,164653), (13799,1407499), (13901,83407),
  (13997,83983), (14051,252919), (14387,431611), (15017,270307), (15083,90499),
  (15107,362569), (15131,1361791), (15149,181789), (15413,369913), (15443,463291),
  (15461,463831), (15881,190573), (15923,95539), (16481,1582177), (16493,989581),
  (16631,99787), (16649,399577), (16703,701527), (16943,203317), (17327,103963),
  (17333,207997), (17519,1366483), (17657,105943), (18119,217429), (18191,545731),
  (18251,109507), (18443,221317), (18731,786703), (18869,905713), (18917,454009),
  (19001,228013), (19013,684469), (19259,231109), (19289,1504543), (19391,814423),
  (19841,119047), (19937,358867), (19949,239389), (19997,119983), (20183,242197),
  (20201,242413), (20681,124087), (20747,497929), (20903,1128763), (21011,126067),
  (21059,252709), (21227,127363), (21383,641491)]

@[expose] def archiveRows : List (ℕ × ℕ) := [
  (197,148026520877923642019707), (227,2841273832378027), (257,28687643305350097667089), (263,50922298279), (281,278038621228045629019),
  (293,11420952481), (311,872776200547425043), (317,2083728172963310127944803), (353,810892621309), (389,28697803824847),
  (401,7548977576358875834269), (419,175299808471469416046269)]

@[expose] def billionRows : List (ℕ × ℕ) := [
  (467,866375599), (809,236350969), (911,3864463), (953,5403511), (971,115477147),
  (1049,9044479), (1091,902241727), (1097,5305093), (1163,10285573), (1277,194040151),
  (1319,4218163), (1367,5856229), (1433,354211807), (1613,80704843), (1697,16077379),
  (1709,800560543), (1871,866781913), (2069,3289711), (2087,27498313), (2273,150959023),
  (2399,4203049), (2609,26189143), (2711,30856603), (2777,7247971), (2801,3949411),
  (2861,23036773), (2969,2298007), (3011,482235739), (3023,2938357), (3083,242212813),
  (3089,9081661), (3119,123100693), (3209,6103519), (3329,3295711), (3347,2429923),
  (3413,48020911), (3449,656082577), (3467,109085689), (3533,2331781), (3803,100901197),
  (3833,40591471), (3863,5354119), (4091,3755539), (4271,21858979), (4409,12433381),
  (4703,181723921), (4721,90728179), (4751,500052253), (4889,75007039), (4931,474352339),
  (5147,113213413), (5261,4577071), (5717,3052879), (5813,80882083), (5861,6435379),
  (5981,31292593), (6131,121393801), (6269,2520139), (6311,24537169), (6359,85236037),
  (6521,16472047), (6653,173084449), (6911,17042527), (7001,642397759), (7013,501148981),
  (7151,2016583), (7229,988840453), (7529,307363897), (7583,250739479), (7589,46217011),
  (7649,98075479), (7757,24713803), (8111,148041973), (8219,7397101), (8231,2815003),
  (8669,37710151), (8681,2083441), (8747,49123153), (8933,10130023), (8963,137617903),
  (8969,191524027), (9227,399104659), (9293,347985679), (9437,65285167), (9521,718987837),
  (9587,3623887), (9629,25824979), (9833,988629487), (9839,96166387), (9887,478431931),
  (9941,65968477), (10091,592926979), (10103,19822087), (10559,27875761), (10631,38781889),
  (10937,34385929), (11027,5226799), (11243,39800221), (11273,2164417), (11351,468909811),
  (11699,6106879), (11831,62325709), (11927,16173013), (12011,709922167), (12197,3146827),
  (12269,52560397), (12569,5580637), (12653,17612977), (12917,2247559), (13001,2964229),
  (13217,799760671), (13367,287925181), (13463,187970407), (13499,9233317), (13553,2032951),
  (13751,190836379), (13829,148938331), (13877,324138967), (14243,2307367), (14249,11883667),
  (14303,221496259), (14321,8162971), (14549,289641493), (14621,184312327), (14657,146951083),
  (14759,843653959), (14831,204934759), (14957,22704727), (15227,2649499), (15287,544920403),
  (15497,6508741), (15761,122084707), (15767,25920949), (15797,38860621), (16127,422269369),
  (16349,339209053), (16427,55293283), (16661,356378791), (16829,28272721), (17117,653595529),
  (17231,2067721), (17291,12657013), (17417,4807093), (17477,301478251), (17783,252554167),
  (17789,113031307), (17957,442065427), (17987,10252591), (18089,2170681), (18257,244826371),
  (18593,4685437), (18839,18876679), (18911,10438873), (19037,28898167), (19139,21244291),
  (19697,20800033), (19793,3681499), (19961,7185961), (20021,15015751), (20123,6882067),
  (20231,44912821), (20663,438510187), (20759,913852699), (20807,18601459), (21323,61666117),
  (21407,161323153)]

/-- For each index the second entry is a certified prime factor of the
geometric sum at 61. -/
@[expose] def rows : List (ℕ × ℕ) := (smallRows ++ archiveRows) ++ billionRows

private def smallProduct : ℕ := 49084036452516206221581607249732333530484210936726287601064765566369822648103276627120497056260768697931949756449501939679237318242115637184848867543264109682513601811787708136172371851212916063937948680040988477399705680376144877409294814907860355617768048981606485471753121125504868708392388806358576025881310408402590444823062313671542468609278192490194946151222741679914929423557555417619692911716925733771703964309401707010165042438011034021035468542900430750561321850386424135763804534663875524090550020246786589402571344327118031416820987761024347757439623751378284926686000253048552935233416250069466755049916241410716337761235007769842955402491420801130893845407602921309969569639074320334654733926978146210924091960151531788865685317297815006968898184778063424750750765723901860357255989913590780783734741356115826714925043766749035673363630961756675712211015510890911466154995501753651190716919337702100023502194843879575353825663894401362445061588353249460789970810801590525776028332521151785190188056765761

private theorem small_no_divisors :
    (List.range 15).all (FiniteThreeHigh.noDivisorBlock smallProduct) = true := by
  decide +kernel

private theorem small_primes : ∀ r ∈ smallRows, Nat.Prime r.2 := by
  have checked : smallRows.all (fun r => decide (1 < r.2 ∧ r.2 ≤ 1415^2 ∧ r.2 ∣ smallProduct)) = true := by
    decide +kernel
  intro r hr
  obtain ⟨lo,hi,dvd⟩ := of_decide_eq_true (List.all_eq_true.mp checked r hr)
  apply FiniteThreeHigh.prime_from_product lo hi dvd
  intro q hq bound
  have hb := List.all_eq_true.mp small_no_divisors ((q-2)/100) (List.mem_range.mpr (by omega))
  exact FiniteThreeHigh.block_not_dvd hb (by omega) (by omega)

private theorem prime6484823 : Nat.Prime 6484823 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,1), (229,1), (14159,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime55185843731 : Nat.Prime 55185843731 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1), (5,1), (23,1), (37,1), (6484823,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime6484823, by simp⟩
  · decide +kernel

private theorem prime818522504661002411 : Nat.Prime 818522504661002411 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1), (5,1), (331,1), (4481,1), (55185843731,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime55185843731, by simp⟩
  · decide +kernel

private theorem prime148026520877923642019707 : Nat.Prime 148026520877923642019707 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1), (3,3), (17,1), (197,1), (818522504661002411,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime818522504661002411, by simp⟩
  · decide +kernel

private theorem prime3999923 : Nat.Prime 3999923 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1), (37,1), (191,1), (283,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime7999847 : Nat.Prime 7999847 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,1), (3999923,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime3999923, by simp⟩
  · decide +kernel

private theorem prime63998777 : Nat.Prime 63998777 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,3), (7999847,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime7999847, by simp⟩
  · decide +kernel

private theorem prime7423858133 : Nat.Prime 7423858133 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,2), (29,1), (63998777,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime63998777, by simp⟩
  · decide +kernel

private theorem prime2841273832378027 : Nat.Prime 2841273832378027 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1), (3,1), (227,1), (281,1), (7423858133,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime7423858133, by simp⟩
  · decide +kernel

private theorem prime856417 : Nat.Prime 856417 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,5), (3,1), (11,1), (811,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime5138503 : Nat.Prime 5138503 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,1), (3,1), (856417,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime856417, by simp⟩
  · decide +kernel

private theorem prime154155091 : Nat.Prime 154155091 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,1), (3,1), (5,1), (5138503,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime5138503, by simp⟩
  · decide +kernel

private theorem prime4624652731 : Nat.Prime 4624652731 := by
  apply prime_of_lucasCheck (a := 14) (factorization := [(2,1), (3,1), (5,1), (154155091,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime154155091, by simp⟩
  · decide +kernel

private theorem prime28687643305350097667089 : Nat.Prime 28687643305350097667089 := by
  apply prime_of_lucasCheck (a := 11) (factorization := [(2,4), (3,1), (7,1), (23,1), (257,1), (733,1), (4261,1), (4624652731,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime4624652731, by simp⟩
  · decide +kernel

private theorem prime50922298279 : Nat.Prime 50922298279 := by
  apply prime_of_lucasCheck (a := 6) (factorization := [(2,1), (3,2), (19,2), (83,1), (263,1), (359,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime103657 : Nat.Prime 103657 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,3), (3,1), (7,1), (617,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime152851 : Nat.Prime 152851 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,1), (3,1), (5,2), (1019,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime6628842169 : Nat.Prime 6628842169 := by
  apply prime_of_lucasCheck (a := 7) (factorization := [(2,3), (3,1), (13,1), (139,1), (152851,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime152851, by simp⟩
  · decide +kernel

private theorem prime265153686761 : Nat.Prime 265153686761 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,3), (5,1), (6628842169,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime6628842169, by simp⟩
  · decide +kernel

private theorem prime164910214251509863 : Nat.Prime 164910214251509863 := by
  apply prime_of_lucasCheck (a := 6) (factorization := [(2,1), (3,1), (103657,1), (265153686761,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime103657, prime265153686761, by simp⟩
  · decide +kernel

private theorem prime278038621228045629019 : Nat.Prime 278038621228045629019 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1), (3,1), (281,1), (164910214251509863,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime164910214251509863, by simp⟩
  · decide +kernel

private theorem prime11420952481 : Nat.Prime 11420952481 := by
  apply prime_of_lucasCheck (a := 19) (factorization := [(2,5), (3,3), (5,1), (7,1), (293,1), (1289,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime137383 : Nat.Prime 137383 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,1), (3,1), (7,1), (3271,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime549533 : Nat.Prime 549533 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2), (137383,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime137383, by simp⟩
  · decide +kernel

private theorem prime3837938473 : Nat.Prime 3837938473 := by
  apply prime_of_lucasCheck (a := 10) (factorization := [(2,3), (3,2), (97,1), (549533,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime549533, by simp⟩
  · decide +kernel

private theorem prime872776200547425043 : Nat.Prime 872776200547425043 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,1), (3,3), (11,1), (311,1), (1231,1), (3837938473,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime3837938473, by simp⟩
  · decide +kernel

private theorem prime39317 : Nat.Prime 39317 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2), (9829,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime140597593 : Nat.Prime 140597593 := by
  apply prime_of_lucasCheck (a := 7) (factorization := [(2,3), (3,1), (149,1), (39317,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime39317, by simp⟩
  · decide +kernel

private theorem prime111353293657 : Nat.Prime 111353293657 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,3), (3,2), (11,1), (140597593,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime140597593, by simp⟩
  · decide +kernel

private theorem prime2083728172963310127944803 : Nat.Prime 2083728172963310127944803 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,1), (3,4), (7,1), (61,1), (317,1), (421,1), (2027,1), (111353293657,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime111353293657, by simp⟩
  · decide +kernel

private theorem prime2486089 : Nat.Prime 2486089 := by
  apply prime_of_lucasCheck (a := 26) (factorization := [(2,3), (3,2), (11,1), (43,1), (73,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime810892621309 : Nat.Prime 810892621309 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2), (3,1), (7,1), (11,1), (353,1), (2486089,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime2486089, by simp⟩
  · decide +kernel

private theorem prime556687 : Nat.Prime 556687 := by
  apply prime_of_lucasCheck (a := 10) (factorization := [(2,1), (3,3), (13,2), (61,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime28697803824847 : Nat.Prime 28697803824847 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,1), (3,1), (13,1), (389,1), (1699,1), (556687,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime556687, by simp⟩
  · decide +kernel

private theorem prime129221 : Nat.Prime 129221 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2), (5,1), (7,1), (13,1), (71,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime11479735199 : Nat.Prime 11479735199 := by
  apply prime_of_lucasCheck (a := 7) (factorization := [(2,1), (43,1), (1033,1), (129221,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime129221, by simp⟩
  · decide +kernel

private theorem prime7548977576358875834269 : Nat.Prime 7548977576358875834269 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2), (3,1), (7,1), (13,2), (71,1), (401,1), (1627,1), (11479735199,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime11479735199, by simp⟩
  · decide +kernel

private theorem prime348217 : Nat.Prime 348217 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,3), (3,1), (11,1), (1319,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime6267907 : Nat.Prime 6267907 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,1), (3,2), (348217,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime348217, by simp⟩
  · decide +kernel

private theorem prime14399293 : Nat.Prime 14399293 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,2), (3,1), (373,1), (3217,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem prime1056506644436425207 : Nat.Prime 1056506644436425207 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,1), (3,1), (1951,1), (6267907,1), (14399293,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime6267907, prime14399293, by simp⟩
  · decide +kernel

private theorem prime175299808471469416046269 : Nat.Prime 175299808471469416046269 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2), (3,2), (11,1), (419,1), (1056506644436425207,1)])
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime1056506644436425207, by simp⟩
  · decide +kernel

private theorem archive_primes : ∀ r ∈ archiveRows, Nat.Prime r.2 := by
  simp only [archiveRows, List.forall_mem_cons]
  exact ⟨prime148026520877923642019707, prime2841273832378027, prime28687643305350097667089, prime50922298279, prime278038621228045629019, prime11420952481, prime872776200547425043, prime2083728172963310127944803, prime810892621309, prime28697803824847, prime7548977576358875834269, prime175299808471469416046269, by simp⟩

private def billionProduct : ℕ := 5067736899334124021457462960961938194433578354273554037278501328039450355574679932355470914003899018477270572510289225862700183374326827595941344803014201864101495449278789938729352404543326505451705655840958853872083916922507694185009426121623149783678345472548271534343692314128488078801182139051488669322010211245329046778303371799760623683811332486139435586538861837694201580758446448655652503566126123513722225157392476741501648255253880782581200433290714059529205209181369691563667450712504348393399461335670733784159813432882449658774623500830875198877024044583536944457299379743184729486630519909657453138775129318630719584431085793852195967773135540935364364582549343490566683589005440051972609276393533198013740229224823759819571735483794293585452015705806098705172536500106008204008616595865173400993318238111787327228229040025049937350152131154303966889811104076531783721151409160059435789290928274770692174515913863494654193297934518339970747700661346236750701261087172859665295228299913688560660475179363458549297706707943543855455897644155869704939011043974284744327242209547717937623776147955118664659704316758387943618293737174287191189309302510405187098715565188108133965495092245579053817272465362311525734967516367832819238941736518200301720933

private theorem billion_no_divisors :
    (List.range 317).all (FiniteThreeHigh.noDivisorBlock billionProduct) = true := by
  decide +kernel

private theorem billion_primes : ∀ r ∈ billionRows, Nat.Prime r.2 := by
  have checked : billionRows.all (fun r => decide (1 < r.2 ∧ r.2 ≤ 31623^2 ∧ r.2 ∣ billionProduct)) = true := by
    decide +kernel
  intro r hr
  obtain ⟨lo,hi,dvd⟩ := of_decide_eq_true (List.all_eq_true.mp checked r hr)
  apply FiniteThreeHigh.prime_from_product lo hi dvd
  intro q hq bound
  have hb := List.all_eq_true.mp billion_no_divisors ((q-2)/100) (List.mem_range.mpr (by omega))
  exact FiniteThreeHigh.block_not_dvd hb (by omega) (by omega)

private theorem arithmetic : ∀ r ∈ rows,
    0 < r.1 ∧ 65 < r.2 ∧ r.2 % 3 = 1 ∧ powMod 61 r.1 r.2 = 1 := by
  have checked : rows.all (fun r => decide
      (0 < r.1 ∧ 65 < r.2 ∧ r.2 % 3 = 1 ∧ powMod 61 r.1 r.2 = 1)) = true := by
    decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr)

/-- Each row supplies a prime and the modular power needed to divide
the divisor sum at any exponent length divisible by its index. -/
theorem row_checked {r : ℕ × ℕ} (h : r ∈ rows) :
    r.2.Prime ∧ 0 < r.1 ∧ 65 < r.2 ∧ r.2 % 3 = 1 ∧ powMod 61 r.1 r.2 = 1 := by
  refine ⟨?_,arithmetic r h⟩
  rcases List.mem_append.mp h with old | billion
  · rcases List.mem_append.mp old with small | archive
    · exact small_primes r small
    · exact archive_primes r archive
  · exact billion_primes r billion

end OddPerfect.FiveThirds.PrimeLengthSieve
