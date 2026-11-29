module

public import OddPerfect.FiveThirdsResidual233
import all OddPerfect.Primitive
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

/-!
# Two distinct prime factors at exponent length 233

BRANCH_MAP: A1. A base-two Fermat witness certifies the geometric sum is
composite. Consecutive integer powers surround the sum at every exponent
from 2 through 1375, and 2^1376 is already larger. Hence a single prime
cannot support the whole sum, even with multiplicity.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction Mathlib.Tactic.Primality

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private def value233 : ℕ := 1598454605013723420458971549735664092195543826759998266258000933120966564916680467648754238806693538202120433279861381839253888908440963244839103852599238333067417847326985775072687812263737000837569651511212842842899525623406252615157085060582960539606820375829981817585974354502261074314152029887238584896442868024480858868289642083562731660543391076332383523286997680401218147884774663081221094201911250793063513

private theorem value_eq : value233 = sixtyOneGeometricSum 233 := by decide +kernel

/-- The base-two Fermat test supplies a deterministic compositeness witness. -/
theorem length_233_sum_composite : ¬(sixtyOneGeometricSum 233).Prime := by
  rw [← value_eq]
  intro prime
  have cop : (2:ℕ).Coprime value233 := by decide +kernel
  have cong := Nat.ModEq.pow_totient cop
  rw [Nat.totient_prime prime] at cong
  have bound : 1 < value233 := by decide +kernel
  have check : powMod 2 (value233-1) value233 ≠ 1 := by decide +kernel
  exact check (by rw [powMod_def,show 2^(value233-1)%value233 = 1%value233 from cong,
    Nat.mod_eq_of_lt bound])

-- A pair gives the last exponent in one consecutive interval and the
-- common integer part of the corresponding real roots.
private def brackets : List (ℕ × ℕ) := [
  (2,1264300045485138555548976561040744357400468389147507532350128875516356599750466415792537183871186103957049521247231092912151924095660408036314111597796920709055749435614675859587522943041818014905361058490487), (3,1169230410453307938383395044349735677290201030837022384751723822121286213258574362332377577283192568229820455801560246763003035536669683438), (4,35556997138188406861987540314309153253123526904100624714207897347470713719637773327690197819615453807157), (5,69301089357321953656513183310532334301920146933425693085290653550587725521010871456), (6,1081309581226998995457835724296088130888377518273889433640534532535864),
  (7,148578916419978225946006365809761923425716571054973125109970), (8,5962968819152789001273846492957729969632078735830438), (9,10534971558190341555600796063901945992129038975), (10,263251000676772269048346405441356272687476), (11,45173302943703655777684673909976907203),
  (12,32883272057795571440054804251438384), (13,72748342123677935130059102298155), (14,385459357675978889895075119717), (15,4107523156406400084816583689), (16,77220261713832523123154008),
  (17,2316986735340365994949170), (18,102640009539118523776396), (19,6312403515207174203636), (20,513079916462116327346), (21,52964603922634481886),
  (22,6721108758508796499), (23,1020602282096394590), (24,181337453543926141), (25,36995424272863812), (26,8529263867631129),
  (27,2192187964934994), (28,620853732916198), (29,191816612697310), (30,64089961432399), (31,22983157188012),
  (32,8787506000785), (33,3561453530080), (34,1522165147196), (35,682953975391), (36,320374795417),
  (37,156564971362), (38,79450635713), (39,41745310934), (40,22651267436), (41,12662786244),
  (42,7277678470), (43,4291846622), (44,2592510126), (45,1601499006), (46,1010248623),
  (47,649897232), (48,425837355), (49,283881270), (50,192341946), (51,132324780),
  (52,92354013), (53,65337747), (54,46820806), (55,33960679), (56,24916936),
  (57,18481260), (58,13849787), (59,10480975), (60,8005620), (61,6169139),
  (62,4794075), (63,3755449), (64,2964372), (65,2357027), (66,1887181),
  (67,1521054), (68,1233760), (69,1006820), (70,826410), (71,682110),
  (72,566016), (73,472088), (74,395682), (75,333208), (76,281869),
  (77,239479), (78,204316), (79,175018), (80,150503), (81,129905),
  (82,112529), (83,97815), (84,85309), (85,74642), (86,65512),
  (87,57671), (88,50916), (89,45078), (90,40018), (91,35619),
  (92,31784), (93,28431), (94,25493), (95,22910), (96,20635),
  (97,18626), (98,16848), (99,15271), (100,13868), (101,12619),
  (102,11503), (103,10504), (104,9610), (105,8806), (106,8083),
  (107,7431), (108,6842), (109,6310), (110,5827), (111,5389),
  (112,4991), (113,4629), (114,4298), (115,3997), (116,3721),
  (117,3468), (118,3237), (119,3024), (120,2829), (121,2649),
  (122,2483), (123,2330), (124,2189), (125,2058), (126,1937),
  (127,1825), (128,1721), (129,1625), (130,1535), (131,1451),
  (132,1373), (133,1301), (134,1233), (135,1169), (136,1110),
  (137,1055), (138,1003), (139,954), (140,909), (141,866),
  (142,825), (143,788), (144,752), (145,718), (146,687),
  (147,657), (148,629), (149,602), (150,577), (151,553),
  (152,530), (153,509), (154,489), (155,470), (156,452),
  (157,434), (158,418), (159,402), (160,387), (161,373),
  (162,360), (163,347), (164,335), (165,323), (166,312),
  (167,302), (168,292), (169,282), (170,273), (171,264),
  (172,255), (173,247), (174,240), (175,232), (176,225),
  (177,218), (178,212), (179,206), (180,200), (181,194),
  (182,188), (183,183), (184,178), (185,173), (186,168),
  (187,164), (188,159), (189,155), (190,151), (191,147),
  (192,143), (193,140), (194,136), (195,133), (196,129),
  (197,126), (198,123), (199,120), (200,117), (201,115),
  (202,112), (203,109), (204,107), (205,104), (206,102),
  (207,100), (208,98), (209,95), (210,93), (211,91),
  (212,89), (213,88), (214,86), (215,84), (216,82),
  (217,81), (218,79), (219,77), (220,76), (221,74),
  (222,73), (223,72), (224,70), (225,69), (226,68),
  (227,66), (228,65), (229,64), (230,63), (231,62),
  (232,61), (233,59), (234,58), (235,57), (236,56),
  (237,55), (239,54), (240,53), (241,52), (242,51),
  (243,50), (245,49), (246,48), (247,47), (249,46),
  (250,45), (252,44), (253,43), (255,42), (256,41),
  (258,40), (260,39), (262,38), (264,37), (266,36),
  (268,35), (270,34), (272,33), (275,32), (277,31),
  (280,30), (283,29), (286,28), (289,27), (292,26),
  (296,25), (300,24), (304,23), (308,22), (313,21),
  (318,20), (323,19), (329,18), (336,17), (343,16),
  (352,15), (361,14), (371,13), (383,12), (397,11),
  (414,10), (434,9), (458,8), (490,7), (532,6),
  (592,5), (687,4), (868,3), (1375,2)]

private def bracketCheck (value : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | first, [] => decide (1376 ≤ first)
  | first, (last,base)::rest =>
    decide (0 < base ∧ first ≤ last ∧ base^last < value ∧ value < (base+1)^first) &&
      bracketCheck value (last+1) rest

private theorem brackets_sound {value e b : ℕ} (limit : e < 1376) (bs : List (ℕ × ℕ))
    (first : ℕ) (start : first ≤ e) (checked : bracketCheck value first bs = true) :
    b^e ≠ value := by
  induction bs generalizing first with
  | nil =>
    have past : 1376 ≤ first := of_decide_eq_true checked
    omega
  | cons row rest ih =>
    obtain ⟨data,next⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨pos,_,lo,hi⟩ := of_decide_eq_true data
    by_cases here : e ≤ row.1
    · by_cases small : b ≤ row.2
      · exact ((Nat.pow_le_pow_left small e).trans_lt ((Nat.pow_le_pow_right pos here).trans_lt lo)).ne
      · have bound := (Nat.pow_le_pow_right (Nat.succ_pos row.2) start).trans
          (Nat.pow_le_pow_left (show row.2+1≤b by omega) e)
        exact (hi.trans_le bound).ne'
    · exact ih (row.1+1) (by omega) next

set_option exponentiation.threshold 1400 in
/-- The 415-digit geometric sum lies strictly between consecutive integer
powers for every exponent at least two. -/
theorem length_233_sum_not_perfect_power (b e : ℕ) (he : 2 ≤ e) :
    b^e ≠ sixtyOneGeometricSum 233 := by
  rw [← value_eq]
  by_cases mid : e < 1376
  · exact brackets_sound mid brackets 2 he (by decide +kernel)
  by_cases base : 2 ≤ b
  · have high : value233 < 2^1376 := by decide +kernel
    exact (high.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 1376 ≤ e by omega)).trans
      (Nat.pow_le_pow_left base e))).ne'
  · have high : 1 < value233 := by decide +kernel
    have cap := Nat.pow_le_pow_left (show b≤1 by omega) e
    rw [one_pow] at cap
    omega

private theorem other_prime {q : ℕ} (prime : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sixtyOneGeometricSum 233 ∧ r ≠ q := by
  let G := sixtyOneGeometricSum 233
  have high : 1 < G := by change 1 < sixtyOneGeometricSum 233; rw [← value_eq]; decide +kernel
  by_contra! only
  have eq : G = q^G.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (by omega : G ≠ 0) (fun hr hd => only _ hr hd)
  by_cases h : 2 ≤ G.primeFactorsList.length
  · exact length_233_sum_not_perfect_power _ _ h eq.symm
  rcases (show G.primeFactorsList.length=0 ∨ G.primeFactorsList.length=1 by omega) with z|o
  · rw [z,pow_zero] at eq
    omega
  · rw [o,pow_one] at eq
    exact length_233_sum_composite (show G.Prime by rw [eq]; exact prime)

private theorem length_233_member_order {v r : ℕ} (hv : 0 < v) (bal : 61*sigma 1 v = 65*v)
    (len : 233 ∣ v.factorization 61+1) (prime : r.Prime) (dvd : r ∣ sixtyOneGeometricSum 233) :
    r ∈ v.primeFactors ∧ orderOf (61:ZMod r)=233 ∧ 233 ∣ r-1 := by
  have p233 : Nat.Prime 233 := by norm_num
  let : Fact (Nat.Prime 233) := ⟨p233⟩
  let : Fact r.Prime := ⟨prime⟩
  have mem := sixty_one_output_mem_of_length (e:=232) hv bal len prime
    ((sixty_one_prime_length_coprime_65 p233 (by decide)).coprime_dvd_left dvd) dvd
  have cop : (sixtyOneGeometricSum 233).Coprime 60 := by rw [← value_eq]; decide +kernel
  have not60 := prime.coprime_iff_not_dvd.mp (cop.coprime_dvd_left dvd)
  have pow := OddPerfect.pow_eq_one_of_dvd_geom_sum (b:=61) (l:=233) dvd
  have unit : ((61:ℕ):ZMod r) ≠ 1 := by
    intro eq
    have cm := (ZMod.natCast_eq_natCast_iff 61 1 r).mp (by simpa using eq)
    exact not60 ((Nat.modEq_iff_dvd' (by decide : 1 ≤ 61)).mp cm.symm)
  have ord := orderOf_eq_prime pow unit
  have nonzero : ((61:ℕ):ZMod r) ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 233≠0)] at pow
    exact zero_ne_one pow
  exact ⟨mem,ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero⟩

/-- Two distinct primes dividing Φ₂₃₃(61) divide the cofactor with exact
order 233 at base 61. The first differs from every eighteenth-lift supplier. -/
theorem cofactor_length_233_two_distinct_primes {v : ℕ} (hv : 0 < v) (bal : 61*sigma 1 v=65*v)
    (len : 233 ∣ v.factorization 61+1) :
    ∃ q ∈ v.primeFactors, ∃ r ∈ v.primeFactors, q≠r ∧
      q ∣ sixtyOneGeometricSum 233 ∧ r ∣ sixtyOneGeometricSum 233 ∧
      orderOf (61:ZMod q)=233 ∧ orderOf (61:ZMod r)=233 ∧
      233 ∣ q-1 ∧ 233 ∣ r-1 ∧ (¬61^2 ∣ q^5-1) ∧
      ∀ s : ℕ, 61^18 ∣ s^5-1 → q ≠ s := by
  obtain ⟨q,qv,qd,qo,qpred,_,_,low,sep⟩ := cofactor_length_233_low_lift hv bal len
  obtain ⟨r,pr,rd,diff⟩ := other_prime (Nat.prime_of_mem_primeFactors qv)
  obtain ⟨rv,ro,rpred⟩ := length_233_member_order hv bal len pr rd
  exact ⟨q,qv,r,rv,diff.symm,qd,rd,qo,ro,qpred,rpred,low,sep⟩

private theorem product_residue_of_twos (xs : List ℕ) (all : ∀ p ∈ xs, p ≡ 2 [MOD 3]) :
    xs.prod ≡ 2^xs.length [MOD 3] := by
  induction xs with
  | nil => exact Nat.ModEq.refl 1
  | cons p rest ih =>
    simpa only [List.prod_cons,List.length_cons,pow_succ'] using
      (all p List.mem_cons_self).mul (ih (fun q h => all q (List.mem_cons_of_mem _ h)))

/-- Under the cofactor residue condition the total number of prime factors
of Φ₂₃₃(61), counted with multiplicity, is odd and at least three. -/
theorem cofactor_length_233_prime_multiplicity {v : ℕ} (hv : 0 < v) (bal : 61*sigma 1 v=65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (len : 233 ∣ v.factorization 61+1) :
    3 ≤ (sixtyOneGeometricSum 233).primeFactorsList.length ∧
      Odd (sixtyOneGeometricSum 233).primeFactorsList.length := by
  let G := sixtyOneGeometricSum 233
  have high : 1 < G := by change 1 < sixtyOneGeometricSum 233; rw [← value_eq]; decide +kernel
  have rem : G ≡ 2 [MOD 3] := by change sixtyOneGeometricSum 233 ≡ 2 [MOD 3]; rw [← value_eq]; decide +kernel
  have no3 : ¬3 ∣ G := by change ¬3 ∣ sixtyOneGeometricSum 233; rw [← value_eq]; decide +kernel
  have no61 : ¬61 ∣ G := by change ¬61 ∣ sixtyOneGeometricSum 233; rw [← value_eq]; decide +kernel
  have residues (p : ℕ) (m : p ∈ G.primeFactorsList) : p ≡ 2 [MOD 3] := by
    have pr := Nat.prime_of_mem_primeFactorsList m
    have dvd := Nat.dvd_of_mem_primeFactorsList m
    have pm := (length_233_member_order hv bal len pr dvd).1
    have notOne : p%3 ≠ 1 := fun one => no61 (hs p pm one ▸ dvd)
    have notZero : p%3 ≠ 0 := fun zero => no3 ((Nat.dvd_of_mod_eq_zero zero).trans dvd)
    change p%3=2%3
    omega
  have prod := Nat.prod_primeFactorsList (by omega : G≠0)
  have residue := product_residue_of_twos G.primeFactorsList residues
  rw [prod] at residue
  have parity : Odd G.primeFactorsList.length := by
    rcases Nat.even_or_odd G.primeFactorsList.length with ⟨k,even⟩|odd
    · rw [even,← two_mul,pow_mul] at residue
      have one : ((2:ℕ)^2)^k ≡ 1 [MOD 3] := by
        simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
      exact False.elim ((by decide : ¬(2:ℕ) ≡ 1 [MOD 3]) (rem.symm.trans (residue.trans one)))
    · exact odd
  have two : 2 ≤ G.primeFactorsList.length := by
    generalize listEq : G.primeFactorsList=xs at prod ⊢
    rcases xs with _|⟨p,xs⟩
    · change 1=G at prod
      omega
    rcases xs with _|⟨q,xs⟩
    · have mem : p ∈ G.primeFactorsList := by rw [listEq]; simp
      have eq : p=G := by simpa using prod
      exact False.elim (length_233_sum_composite (show G.Prime by rw [← eq]; exact Nat.prime_of_mem_primeFactorsList mem))
    · simp
  refine ⟨?_,parity⟩
  obtain ⟨k,hk⟩ := parity
  change 3 ≤ G.primeFactorsList.length
  omega

end OddPerfect.FiveThirds
