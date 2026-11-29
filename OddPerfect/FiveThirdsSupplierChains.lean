module

public import Mathlib.Data.Nat.Prime.Defs
import all OddPerfect.FiveThirdsSparseSupplierCertificate
import Mathlib.Tactic.Primality.Lucas

/-!
# Fifth-block factor chains through supplier 10000

BRANCH_MAP: ROOT. Exclude every at-most-two-fourth-power five-thirds candidate
whose unique fifth-block supplier is at most 10000, regardless of either high
exponent. For each prime one modulo fifteen in the interval, a prime divisor
of its fifth block leads to 7 or 11 by successive quadratic divisor sums.
-/

public section

namespace OddPerfect.FiveThirds

namespace SupplierChains

open SparseSupplier Mathlib.Tactic.Primality

private def quadratic (x : ℕ) := x^2+x+1
private def fifth (p : ℕ) := p^4+p^3+p^2+p+1

/-- Permit 128-bit prime witnesses, including the quadratic output for 9721. -/
private def longLucas (p a : ℕ) (fs : List (ℕ×ℕ)) : Bool :=
  p%2==1 && fastPower 32 a ((p-1)/2) p==p-1 &&
    fs.all (fun f => f.1==2 || fastPower 32 a ((p-1)/f.1) p != 1) &&
    (fs.map fun f => f.1^f.2).prod==p-1

private theorem longLucas_sound {p a : ℕ} {fs : List (ℕ×ℕ)} (hsize : p<16^32)
    (hf : ∀ f∈fs, f.1.Prime) (hc : longLucas p a fs=true) : p.Prime := by
  apply prime_of_lucasCheck hf
  have ep (r : ℕ) := fastPower_eq 32 a ((p-1)/r) p
    ((Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ _).trans_lt hsize))
  simpa only [longLucas,lucasCheck,ep] using hc

private def certified (s : Sieve) (bank : Bank) (p : ℕ) : Bool :=
  if p≤100000000 then basePrime s p else (bank.lookup p).isSome

private def checkPrime (s : Sieve) (bank : Bank) (p : ℕ) (row : Row) : Bool :=
  p<16^32 && row.2.all (fun f => f.1<p && certified s bank f.1) && longLucas p row.1 row.2

private theorem certified_sound {s : Sieve} (hs : s.Valid) {bank : Bank}
    (hb : bank.every (checkPrime s bank)=true) (p : ℕ) (hc : certified s bank p=true) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    unfold certified at hc
    split at hc
    · exact basePrime_sound hs hc
    · obtain ⟨row,hr⟩ := Option.isSome_iff_exists.mp hc
      have hrow := Bank.lookup_checked hb hr
      simp only [checkPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hrow
      exact longLucas_sound hrow.1.1 (fun f hf => ih f.1 (hrow.1.2 f hf).1 (hrow.1.2 f hf).2) hrow.2

private def sieve : Sieve := ⟨30625201677989010204237376278681184909119088849598579479813750383335930192416608650562643913961595187427122005104960276816584984764856285495776304811454230786223321725960572773824890707341352263047406931180863944947, 32204323134326107484831928562361139704272408038397657633810372312035437848211702527865171681815325315214864031708570600197837013897474187081530591173338413185795586350793973814528398624421866026625597735818086034535519223265429528871329420367744053123495317633104762693962921968714661724170137831176849442845264362839448437813399495282534641887928541147113320302433786059057586018233790003891971864810194245200977507617013813211655540792194581334841, sharedSieve.rough⟩

private def bank : Bank :=
  (.node 150835624351 (15,[(2,1),(3,1),(5,2),(13313,1),(75533,1)]) (.node 1658264591 (11,[(2,1),(5,1),(1423,1),(116533,1)]) (.node 366336401 (11,[(2,4),(5,2),(17,2),(3169,1)]) (.node 169942181 (2,[(2,2),(5,1),(883,1),(9623,1)]) (.node 131663471 (7,[(2,1),(5,1),(17,1),(774491,1)]) (.node 104670301 (11,[(2,2),(3,1),(5,2),(7,1),(49843,1)]) .nil .nil) (.node 146431393 (7,[(2,5),(3,1),(59,1),(103,1),(251,1)]) .nil .nil)) (.node 194796181 (2,[(2,2),(3,2),(5,1),(61,1),(113,1),(157,1)]) (.node 172368611 (2,[(2,1),(5,1),(17,1),(1013933,1)]) .nil .nil) (.node 310565953 (15,[(2,6),(3,2),(43,1),(12539,1)]) .nil .nil))) (.node 660946031 (7,[(2,1),(5,1),(66094603,1)]) (.node 516937051 (2,[(2,1),(3,2),(5,2),(7,1),(379,1),(433,1)]) (.node 386133731 (2,[(2,1),(5,1),(67,1),(576319,1)]) .nil .nil) (.node 585725573 (2,[(2,2),(146431393,1)]) .nil .nil)) (.node 1446260951 (7,[(2,1),(5,2),(229,1),(126311,1)]) (.node 968630281 (7,[(2,3),(3,1),(5,1),(23,1),(71,1),(4943,1)]) .nil .nil) .nil))) (.node 26136721201 (13,[(2,4),(3,1),(5,2),(1193,1),(18257,1)]) (.node 9339625991 (11,[(2,1),(5,1),(18413,1),(50723,1)]) (.node 5041911151 (33,[(2,1),(3,3),(5,2),(3734749,1)]) (.node 4211171771 (2,[(2,1),(5,1),(13,1),(67,1),(101,1),(4787,1)]) .nil .nil) (.node 7545076367 (5,[(2,1),(167,1),(233,1),(96953,1)]) .nil .nil)) (.node 23967594361 (17,[(2,3),(3,3),(5,1),(23,1),(964879,1)]) (.node 20845133501 (2,[(2,2),(5,3),(61,1),(683447,1)]) .nil .nil) .nil)) (.node 66571976881 (13,[(2,4),(3,2),(5,1),(17,1),(47,1),(97,1),(1193,1)]) (.node 46398443941 (6,[(2,2),(3,2),(5,1),(43,1),(5994631,1)]) (.node 26642814967 (3,[(2,1),(3,2),(53,1),(27927479,1)]) .nil .nil) (.node 58541663681 (6,[(2,6),(5,1),(373,1),(490463,1)]) .nil .nil)) (.node 132484126981 (6,[(2,2),(3,1),(5,1),(17,1),(103,1),(1261033,1)]) (.node 125297122061 (2,[(2,2),(5,1),(11,1),(3691,1),(154303,1)]) .nil .nil) .nil)))) (.node 35576975028041 (6,[(2,3),(5,1),(43,3),(107,1),(104549,1)]) (.node 4126364997061 (7,[(2,2),(3,1),(5,1),(71,1),(968630281,1)]) (.node 322099207841 (3,[(2,5),(5,1),(41,1),(49100489,1)]) (.node 193091463181 (10,[(2,2),(3,2),(5,1),(7,1),(11,1),(13931563,1)]) (.node 150901527341 (2,[(2,2),(5,1),(7545076367,1)]) .nil .nil) (.node 212106891383 (5,[(2,1),(37,1),(167,1),(17163529,1)]) .nil .nil)) (.node 728490827299 (2,[(2,1),(3,1),(13,1),(9339625991,1)]) (.node 416450882401 (41,[(2,5),(3,1),(5,2),(7,2),(3541249,1)]) .nil .nil) .nil)) (.node 12140175774781 (10,[(2,2),(3,2),(5,1),(31,1),(197,1),(11043953,1)]) (.node 5836126675721 (7,[(2,3),(5,1),(11,1),(17,1),(19,1),(107,1),(223,1),(1721,1)]) (.node 5663560354741 (2,[(2,2),(3,3),(5,1),(491,1),(21360641,1)]) .nil .nil) (.node 7284908272991 (13,[(2,1),(5,1),(728490827299,1)]) .nil .nil)) (.node 19464092515291 (7,[(2,1),(3,1),(5,1),(113,1),(5557,1),(1033223,1)]) (.node 18246664520771 (2,[(2,1),(5,1),(7,1),(58171,1),(4481041,1)]) .nil .nil) .nil))) (.node 718247912206681 (11,[(2,3),(3,2),(5,1),(43,1),(46398443941,1)]) (.node 229665101476441 (13,[(2,3),(3,1),(5,1),(7,1),(97,1),(2053,1),(1372951,1)]) (.node 155588291031361 (13,[(2,6),(3,1),(5,1),(11,1),(29,1),(47,1),(10809787,1)]) (.node 111691939336921 (14,[(2,3),(3,5),(5,1),(37,1),(310565953,1)]) .nil .nil) (.node 174032027589661 (10,[(2,2),(3,1),(5,1),(31,1),(181,1),(516937051,1)]) .nil .nil)) (.node 393779347292521 (38,[(2,3),(3,2),(5,1),(7,1),(37,1),(3851,1),(1096673,1)]) (.node 297677521963621 (10,[(2,2),(3,3),(5,1),(23,1),(23967594361,1)]) .nil .nil) .nil)) (.node 1786152132336241 (11,[(2,4),(3,5),(5,1),(27527,1),(3337823,1)]) (.node 1084506645753961 (23,[(2,3),(3,1),(5,1),(11,1),(13,1),(6133,1),(10304857,1)]) (.node 900390125669581 (40,[(2,2),(3,2),(5,1),(7,1),(13,1),(37,1),(59,1),(131,1),(167,1),(1151,1)]) .nil .nil) (.node 1162346716342261 (10,[(2,2),(3,2),(5,1),(97,1),(66571976881,1)]) .nil .nil)) (.node 1063446479949767456098938115441 (19,[(2,4),(3,5),(5,1),(7,1),(401,1),(27527,1),(3337823,1),(212106891383,1)]) (.node 57810445817662660802401 (11,[(2,5),(3,2),(5,2),(7,2),(79,1),(3541249,1),(585725573,1)]) .nil .nil) .nil)))))

private def paths : List (ℕ×List ℕ) := [
  (31,[11]), (61,[21491,1097113,37,7]), (151,[104670301,1549,7]),
  (181,[11]), (211,[1361,142591,586741,163,7]), (241,[11106421,7]),
  (271,[4313591,7]), (331,[37861,37,7]), (421,[11]),
  (541,[169942181,109,7]), (571,[1831,7]), (601,[26136721201,67,7]),
  (631,[11]), (661,[165811,7]), (691,[11]),
  (751,[11]), (811,[12774841,7]), (991,[193091463181,31,331,7]),
  (1021,[11]), (1051,[14275091,37,7]), (1171,[11]),
  (1201,[416450882401,57810445817662660802401,181,79,7]), (1231,[131663471,7]), (1291,[11]),
  (1321,[211,37,7]), (1381,[822761,7]), (1471,[2941691,7]),
  (1531,[691,8389,601,9277,7]), (1621,[11]), (1741,[11]),
  (1801,[20845133501,9643,7]), (1831,[11]), (1861,[58541663681,7]),
  (1951,[11]), (2011,[11]), (2131,[4126364997061,163,7]),
  (2161,[11]), (2221,[271241,46549,829,1087,7]), (2251,[125297122061,5026837,7]),
  (2281,[11]), (2311,[4001,7]), (2341,[11]),
  (2371,[81536491,67,7]), (2521,[132484126981,139,499,7]), (2551,[2221,7]),
  (2671,[11]), (2731,[11]), (2791,[12140175774781,1453,7]),
  (2851,[23468881,7]), (2971,[331,7]), (3001,[11]),
  (3061,[11]), (3121,[2711,7]), (3181,[16831651,7]),
  (3271,[11]), (3301,[7824671,6961,571,7]), (3331,[11]),
  (3361,[25323821,79,7]), (3391,[11]), (3511,[31,331,7]),
  (3541,[427001,163,7]), (3571,[322099207841,37,7]), (3631,[31,331,7]),
  (3691,[31,331,7]), (3931,[11]), (4021,[10891,67,7]),
  (4051,[11]), (4111,[36871,7]), (4201,[660946031,7]),
  (4231,[9151,7]), (4261,[11]), (4441,[2081,7]),
  (4561,[645661,7]), (4591,[11]), (4621,[1201,7]),
  (4651,[11]), (4801,[11]), (4831,[54581,7]),
  (4861,[111691939336921,109,7]), (4951,[305771,7]), (5011,[4211171771,7]),
  (5101,[5021,7]), (5281,[155588291031361,26317,7]), (5431,[174032027589661,127,5419,31,331,7]),
  (5521,[1708541,7]), (5581,[11]), (5641,[11]),
  (5701,[11]), (5791,[11]), (5821,[229665101476441,43,631,433,37,7]),
  (5851,[251561,7]), (5881,[5836126675721,1216087,67,7]), (6091,[541,7]),
  (6121,[11]), (6151,[191,7]), (6211,[297677521963621,7]),
  (6271,[421,59221,7687,7459,7]), (6301,[11]), (6361,[11]),
  (6421,[19976441,7]), (6451,[11]), (6481,[31,331,7]),
  (6571,[11]), (6661,[393779347292521,331,7]), (6691,[11]),
  (6781,[11]), (6841,[1658264591,7]), (6871,[2121941,26642814967,2551,79,7]),
  (6961,[11]), (6991,[431,7]), (7321,[241,19441,7]),
  (7351,[11]), (7411,[19464092515291,7]), (7561,[11]),
  (7591,[5041911151,7]), (7621,[11]), (7681,[11]),
  (7741,[718247912206681,37,7]), (7951,[11]), (8011,[11]),
  (8101,[11]), (8161,[571,7]), (8191,[900390125669581,6703,7]),
  (8221,[11]), (8311,[7284908272991,163,7]), (8431,[11]),
  (8461,[5663560354741,7]), (8521,[150835624351,194796181,19,127,5419,31,331,7]), (8581,[1084506645753961,43,631,433,37,7]),
  (8641,[366336401,7]), (8731,[1162346716342261,7]), (8761,[11]),
  (8821,[1051,368551,8599,19,127,5419,31,331,7]), (8941,[11]), (8971,[18246664520771,181,79,7]),
  (9001,[11]), (9091,[11]), (9151,[1446260951,7]),
  (9181,[11311,37,7]), (9241,[35576975028041,211,37,7]), (9391,[211,37,7]),
  (9421,[11]), (9511,[86531,7]), (9601,[11]),
  (9631,[172368611,7]), (9661,[11]), (9721,[1786152132336241,1063446479949767456098938115441,453289,7]),
  (9781,[19541,7]), (9811,[150901527341,163,7]), (9871,[11]),
  (9901,[386133731,7]), (9931,[11])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem sieveValid : sieve.Valid :=
  ⟨by decide +kernel,by decide +kernel,sieve_valid.rough⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem bankValid : bank.every (checkPrime sieve bank)=true := by decide +kernel

private def keys := paths.map Prod.fst

private def checkTail (p q : ℕ) : List ℕ → Bool
  | [] => q==7 || q==11
  | r::rs => decide (q≠3 ∧ q≠5 ∧ q≠p ∧ 7≤r ∧ r∣quadratic q) &&
      certified sieve bank r && checkTail p r rs

private def checkPath (z : ℕ×List ℕ) : Bool :=
  match z.2 with
  | [] => false
  | q::qs => certified sieve bank q && decide (q≠5 ∧ q∣fifth z.1) && checkTail z.1 q qs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathsValid : ∀ z∈paths, checkPath z=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem progression : ∀ i∈List.range 334,
    let p := 1+30*i
    p=1 ∨ p∈keys ∨ ∃ a∈List.range 101, 2≤a ∧ a<p ∧ a∣p := by decide +kernel

private theorem key_mem {p : ℕ} (hp : p.Prime) (hp15 : p%15=1) (hle : p≤10000) : p∈keys := by
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have eq : 1+30*(p/30)=p := by omega
  have h := progression (p/30) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [eq] at h
  rcases h with he|hkey|⟨d,_,hd,hl,dvd⟩
  · exact (hp.ne_one he).elim
  · exact hkey
  · exact (Nat.not_prime_of_dvd_of_lt dvd hd hl hp).elim

private theorem tail_impossible {p : ℕ} (S : ℕ → Prop) (h7 : ¬S 7) (h11 : ¬S 11)
    (step : ∀ q : ℕ, S q → q.Prime → q≠3 → q≠5 → q≠p → ∀ r : ℕ, r.Prime → 7≤r →
      r∣quadratic q → S r) (qs : List ℕ) (q : ℕ) (hS : S q) (hq : q.Prime)
    (hc : checkTail p q qs=true) : False := by
  induction qs generalizing q with
  | nil =>
    simp only [checkTail,Bool.or_eq_true,beq_iff_eq] at hc
    rcases hc with rfl|rfl
    · exact h7 hS
    · exact h11 hS
  | cons r rs ih =>
    simp only [checkTail,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hn3,hn5,hnp,hlo,div⟩,pr⟩,tail⟩ := hc
    have hr := certified_sound sieveValid bankValid r pr
    exact ih r (step q hS hq hn3 hn5 hnp r hr hlo div) hr tail

end SupplierChains

open SupplierChains in
/-- Every eligible small supplier forces 7 or 11 under the two divisor-sum
rules. The predicate can describe the prime support of an actual candidate. -/
theorem supplier_chain_impossible {p : ℕ} (hp : p.Prime) (hp15 : p%15=1) (hub : p≤10000)
    (S : ℕ → Prop) (h7 : ¬S 7) (h11 : ¬S 11)
    (hstart : ∀ q : ℕ, q.Prime → q≠5 → q∣p^4+p^3+p^2+p+1 → S q)
    (hstep : ∀ q : ℕ, S q → q.Prime → q≠3 → q≠5 → q≠p →
      ∀ r : ℕ, r.Prime → 7≤r → r∣q^2+q+1 → S r) : False := by
  obtain ⟨⟨b,steps⟩,hm,eq⟩ := List.mem_map.mp (key_mem hp hp15 hub)
  change b=p at eq
  subst b
  have hc := pathsValid (p,steps) hm
  cases steps with
  | nil => contradiction
  | cons q qs =>
    simp only [checkPath,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨pr,hn5,div⟩,tail⟩ := hc
    have hq := certified_sound sieveValid bankValid q pr
    exact tail_impossible S h7 h11 hstep qs q (hstart q hq hn5 div) hq tail

end OddPerfect.FiveThirds
