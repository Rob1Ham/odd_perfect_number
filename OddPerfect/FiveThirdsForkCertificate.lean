module

public import OddPerfect.FiveThirdsSupplierChainClosure
import all OddPerfect.FiveThirdsSupplierChains
import all OddPerfect.FiveThirdsSparseSupplierCertificate
import all OddPerfect.FiveThirdsSixtyOneFourthLengthThree
import all OddPerfect.FiveThirdsSixtyOneFourLarge

/-!
# Forks in the square and fifth-power divisor-sum chains

BRANCH_MAP: ROOT. Under the cap of two distinct prime fourth powers and exact 5,
exclude every ordinary prime base through 1000 and every exponent length at 3
having a prime factor at most 97. If a source could equal the high supplier,
the graph checks both a square output and a fifth-block output. Every edge
leads to an already excluded prime.
-/

public section
namespace OddPerfect.FiveThirds
namespace ForkCertificate
open SparseSupplier

private def sieve : Sieve := ⟨603096149381305949754008542422840851029264994868316240918388741666097342846432112443834001673137899615858713039218768635769141504312484924410596362086272518521067857915320329120192804171347333143613555469170273882238471220659111617537058252364749781159709257218295114280443458299547830557385300531522375111606804930824568173857425403856075443957297891013442956677937047795427803559227084915983219708014374202998541912734487293227998359893787231791845149688872124206401404581296988913664312990546580968561424402905515841446415600477202164174760268026653,2148041703482032858309234683396485020597137338343004739081996472990471772572216907332318112106962173275687858676522123987983470547841818735018192201779070431067606365731399775171652817896793980597559904985005478889714654165313147942823892343935733456138082109468321696504281097660230087,sharedSieve.rough⟩

private def bank : Bank :=
  (.node 374857981681 (11,[(2,4),(3,1),(5,1),(7,1),(13,1),(17163827,1)]) (.node 7210204801 (11,[(2,7),(3,1),(5,2),(37,1),(53,1),(383,1)]) (.node 1089585257 (3,[(2,3),(23,1),(43,1),(137713,1)]) (.node 432853009 (11,[(2,4),(3,1),(7,1),(23,1),(79,1),(709,1)]) (.node 201252871 (33,[(2,1),(3,3),(5,1),(7,1),(13,1),(8191,1)]) .nil .nil) .nil) (.node 2664097031 (7,[(2,1),(5,1),(7,1),(17,1),(521,1),(4297,1)]) .nil .nil)) (.node 156297611269 (6,[(2,2),(3,2),(23,1),(31,1),(37,1),(199,1),(827,1)]) (.node 15768033143 (5,[(2,1),(73,1),(547,1),(197441,1)]) (.node 14425532687 (5,[(2,1),(53,1),(59,1),(67,1),(173,1),(199,1)]) .nil .nil) .nil) (.node 162433359941 (3,[(2,2),(5,1),(257,1),(2663,1),(11867,1)]) .nil .nil))) (.node 106635202021694873519 (11,[(2,1),(73,1),(69379,1),(10527365572277,1)]) (.node 10527365572277 (2,[(2,2),(7,1),(293,1),(32533,1),(39443,1)]) (.node 3737657091169 (37,[(2,5),(3,2),(7,1),(11,1),(13,1),(19,1),(151,1),(4519,1)]) (.node 716215769249 (3,[(2,5),(7,2),(2027,1),(225343,1)]) .nil .nil) .nil) (.node 2460029275585695241 (11,[(2,3),(3,2),(5,1),(7,1),(29,1),(47,1),(716215769249,1)]) .nil .nil)) (.node 3754733257489862401973357979128773 (5,[(2,2),(3,1),(11,2),(61,1),(71,1),(547,1),(1093,1),(2664097031,1),(374857981681,1)]) (.node 13250490203215804983470941 (6,[(2,2),(3,1),(5,1),(19,1),(109,1),(106635202021694873519,1)]) (.node 26600739479555530627801 (23,[(2,3),(3,2),(5,2),(7,2),(11,1),(61,1),(1709,1),(10789,1),(24376949,1)]) .nil .nil) .nil) (.node 167879700857640263655556523465637780637 (5,[(2,2),(3,2),(17,1),(19,1),(1089585257,1),(13250490203215804983470941,1)]) .nil .nil))))

private def graph : List (ℕ × List ℕ) := [
  (603901,[7,26600739479555530627801]), (26600739479555530627801,[167879700857640263655556523465637780637,3331]), (3331,[13]), (167879700857640263655556523465637780637,[13]),
  (1093,[398581]), (398581,[1621,1866871]), (1866871,[19,41]), (1621,[7]),
  (76631,[7]), (432853009,[3259]), (3259,[7]), (15768033143,[7]),
  (3754733257489862401973357979128773,[7]), (221101,[37,1601]), (1601,[37]), (14425532687,[109]),
  (13097927,[19]), (797161,[61,2671]), (2671,[7]), (1223,[19]),
  (1597,[73]), (1871,[7]), (997,[13]), (991,[7]),
  (983,[9391]), (9391,[7]), (977,[7]), (971,[13]),
  (967,[67]), (953,[5023]), (5023,[7]), (947,[7]),
  (941,[811]), (937,[292969]), (292969,[61]), (929,[5503]),
  (5503,[61]), (919,[7]), (911,[830833]), (830833,[13]),
  (907,[7]), (887,[13]), (883,[260191]), (260191,[13,31]),
  (881,[19]), (863,[7]), (859,[246247]), (246247,[19]),
  (857,[735307]), (735307,[19]), (839,[704761]), (704761,[72931,101]),
  (72931,[4327,2161]), (2161,[13]), (4327,[1033]), (1033,[7]),
  (829,[211]), (827,[684757]), (684757,[156297611269]), (156297611269,[7]),
  (821,[7]), (811,[31]), (809,[7]), (797,[157]),
  (787,[37]), (773,[598303]), (598303,[337]), (769,[6367]),
  (6367,[7]), (761,[579883]), (579883,[79]), (757,[13]),
  (751,[7]), (743,[552793]), (552793,[19]), (739,[7]),
  (733,[19]), (727,[176419]), (176419,[13]), (719,[487]),
  (701,[492103]), (492103,[307]), (691,[8389]), (8389,[379]),
  (683,[7]), (677,[459007]), (459007,[13]), (673,[151201]),
  (151201,[853,32588741]), (32588741,[13]), (853,[5647]), (5647,[31]),
  (661,[145861]), (145861,[7,131]), (659,[13]), (653,[7]),
  (647,[211]), (643,[1423]), (1423,[7]), (641,[7]),
  (619,[6733]), (6733,[877]), (877,[7]), (617,[3931]),
  (3931,[7]), (613,[7]), (607,[13]), (601,[13]),
  (599,[7]), (593,[163]), (587,[547]), (577,[19]),
  (571,[7]), (569,[7]), (563,[31]), (557,[7]),
  (547,[163]), (541,[7]), (523,[13]), (521,[31]),
  (509,[6037]), (6037,[6529]), (6529,[13]), (503,[13]),
  (499,[7]), (491,[37]), (487,[7]), (479,[43]),
  (467,[19]), (463,[3769]), (3769,[109]), (461,[373]),
  (457,[7]), (449,[2083]), (2083,[7]), (443,[7]),
  (439,[67]), (431,[7]), (421,[59221]), (59221,[7687,2460029275585695241]),
  (2460029275585695241,[1846951,151]), (1846951,[67,31]), (7687,[139]), (419,[13]),
  (409,[55897]), (55897,[7]), (401,[7]), (397,[1699]),
  (1699,[13]), (389,[7]), (383,[147073]), (147073,[7210204801]),
  (7210204801,[7,54151]), (54151,[31,11]), (379,[61]), (373,[7]),
  (359,[7]), (353,[6577]), (6577,[7]), (349,[19]),
  (347,[7]), (337,[43]), (317,[7]), (313,[181]),
  (311,[5107]), (5107,[7]), (293,[86143]), (86143,[31]),
  (283,[367]), (281,[109]), (277,[7]), (271,[24571]),
  (24571,[201252871,1466741]), (1466741,[13]), (201252871,[19,1471]), (269,[13]),
  (263,[7]), (257,[61]), (251,[1471]), (1471,[823]),
  (823,[7]), (241,[19441]), (19441,[7,11]), (239,[3019]),
  (3019,[7]), (233,[7]), (229,[181]), (227,[709]),
  (709,[7]), (223,[16651]), (16651,[19,31]), (211,[13]),
  (199,[13267]), (13267,[7]), (197,[2053]), (2053,[7]),
  (193,[7]), (191,[7]), (179,[7]), (173,[30103]),
  (30103,[19]), (167,[28057]), (28057,[13]), (163,[7]),
  (157,[8269]), (8269,[7]), (151,[7]), (149,[7]),
  (139,[13]), (137,[7]), (113,[13]), (109,[7]),
  (107,[7]), (103,[3571]), (3571,[13]), (101,[10303]),
  (10303,[5827]), (5827,[13]), (97,[3169]), (3169,[3348577]),
  (3348577,[3737657091169]), (3737657091169,[181]), (181,[79]), (89,[8011]),
  (8011,[13]), (83,[367]), (367,[13]), (79,[7]),
  (73,[1801]), (1801,[7]), (71,[5113]), (5113,[8715961]),
  (8715961,[7,162433359941]), (162433359941,[3433]), (3433,[43]), (67,[7]),
  (59,[3541]), (3541,[37]), (53,[7]), (47,[61]),
  (61,[]), (41,[1723]), (1723,[990151]), (990151,[147739,131]),
  (131,[17293]), (17293,[13]), (147739,[7]), (29,[13]),
  (23,[7]), (19,[127]), (127,[5419]), (5419,[31]),
  (31,[331]), (331,[7]), (17,[307]), (307,[43]),
  (43,[631]), (631,[433]), (433,[37]), (37,[7]),
  (13,[]), (11,[]), (7,[])]

private def lengths : List (ℕ × ℕ) := [
  (3,13), (5,11), (7,1093), (11,23),
  (13,797161), (17,1871), (19,1597), (23,47),
  (29,59), (31,683), (37,13097927), (41,83),
  (43,431), (47,1223), (53,107), (59,14425532687),
  (61,603901), (67,221101), (71,3754733257489862401973357979128773), (73,15768033143),
  (79,432853009), (83,167), (89,179), (97,76631)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem sieveValid : sieve.Valid :=
  ⟨by decide +kernel, by decide +kernel, SparseSupplier.sieve_valid.rough⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem bankValid : bank.every (SupplierChains.checkPrime sieve bank)=true := by
  decide +kernel

private def isPrime (q : ℕ) := SupplierChains.certified sieve bank q

private theorem checkedPrime {q : ℕ} (hc : isPrime q=true) : q.Prime :=
  SupplierChains.certified_sound sieveValid bankValid q hc

private def edge (v : ℕ) (remaining : List (ℕ × List ℕ)) (targets : List ℕ) : Bool :=
  targets.any fun q => isPrime q && decide (7≤q ∧ q∣v ∧ q∈remaining.map Prod.fst)

private def rowOK (x : ℕ) (targets : List ℕ) (remaining : List (ℕ × List ℕ)) : Bool :=
  decide (x=7 ∨ x=11 ∨ x=13 ∨ x=61) ||
    (isPrime x && decide (7≤x) && edge (x^2+x+1) remaining targets &&
      (decide (x≤10000 ∨ x%15≠1) || edge (x^4+x^3+x^2+x+1) remaining targets))

private def graphOK : List (ℕ × List ℕ) → Bool
  | [] => true
  | (x,targets)::rest => rowOK x targets rest && graphOK rest

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem graphValid : graphOK graph=true := by decide +kernel

private theorem edge_sound {v : ℕ} {remaining : List (ℕ × List ℕ)} {targets : List ℕ}
    (h : edge v remaining targets=true) :
    ∃ q, q.Prime ∧ 7≤q ∧ q∣v ∧ q∈remaining.map Prod.fst := by
  obtain ⟨q,_,hc⟩ := List.any_eq_true.mp h
  obtain ⟨pr,hq⟩ := Bool.and_eq_true_iff.mp hc
  exact ⟨q,checkedPrime pr,of_decide_eq_true hq⟩

private theorem graph_sound {N p : ℕ} (s : FiveThirdsSupplierChain N p)
    (rs : List (ℕ × List ℕ)) (hc : graphOK rs=true) :
    ∀ x∈rs.map Prod.fst, ¬x∣N := by
  induction rs with
  | nil => simp
  | cons hd rest ih =>
    obtain ⟨x,targets⟩ := hd
    obtain ⟨row,tail⟩ := Bool.and_eq_true_iff.mp hc
    intro z hz
    rcases List.mem_cons.mp hz with he|hm
    · change z=x at he
      subst z
      simp only [rowOK,Bool.or_eq_true_iff,Bool.and_eq_true,decide_eq_true_eq] at row
      rcases row with (rfl|rfl|rfl|rfl)|⟨⟨⟨xp,xmin⟩,sq⟩,role⟩
      · exact s.no7
      · exact s.no11
      · exact s.no_thirteen_sixty_one.1
      · exact s.no_thirteen_sixty_one.2
      intro hdvd
      by_cases heq : x=p
      · subst x
        have f := role.resolve_left (by have := s.supplier_gt_ten_thousand; have := s.p15; omega)
        obtain ⟨q,qp,lo,hv,hm⟩ := edge_sound f
        exact ih tail q hm (s.start q qp (by omega) hv)
      · obtain ⟨q,qp,lo,hv,hm⟩ := edge_sound sq
        exact ih tail q hm (s.step x hdvd (checkedPrime xp) (by omega) (by omega) heq q qp lo hv)
    · exact ih tail z hm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem baseCoverage : ∀ i∈List.range 500,
    let x := 2*i+1
    x<7 ∨ x∈graph.map Prod.fst ∨ ∃ d∈List.range 33, 2≤d ∧ d<x ∧ d∣x := by
  decide +kernel

private theorem base_mem {x : ℕ} (xp : x.Prime) (lo : 7≤x) (hi : x≤1000) :
    x∈graph.map Prod.fst := by
  have odd := xp.eq_two_or_odd.resolve_left (by omega)
  have eq : 2*(x/2)+1=x := by omega
  have hc := baseCoverage (x/2) (List.mem_range.mpr (by omega))
  dsimp only at hc
  rw [eq] at hc
  rcases hc with low|mem|⟨d,_,hd,hl,dvd⟩
  · omega
  · exact mem
  · exact (Nat.not_prime_of_dvd_of_lt dvd hd hl xp).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lengthCoverage : ∀ l∈List.range 98, 2<l → l.Prime → l∈lengths.map Prod.fst := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem lengthValues : ∀ z∈lengths, isPrime z.2=true ∧ 7≤z.2 ∧
    z.2∈graph.map Prod.fst ∧ z.2∣∑ j∈Finset.range z.1, (3:ℕ)^j := by
  decide +kernel

end ForkCertificate

open ForkCertificate

/-- A prime factor other than 3 or 5 cannot occur between 7 and 1000 in
the two-fourth-power branch of the exact-five case. -/
theorem FiveThirdsSupplierChain.fork_no_prime_le_1000 {N p q : ℕ} (s : FiveThirdsSupplierChain N p)
    (hq : q.Prime) (hlo : 7≤q) (hhi : q≤1000) : ¬q∣N :=
  graph_sound s _ graphValid q (base_mem hq hlo hhi)

/-- Every prime divisor of the exponent length at 3 exceeds 97. -/
theorem FiveThirdsSupplierChain.fork_no_prime_length_le_97 {N p l : ℕ} (s : FiveThirdsSupplierChain N p)
    (hl : l.Prime) (hhi : l≤97) : ¬l∣N.factorization 3+1 := by
  intro hdiv
  rcases hl.eq_two_or_odd with rfl|ho
  · have even := Nat.even_iff.mp (even_away_five s.odd s.perfect s.five (by decide : 3≠5))
    omega
  · have low := hl.two_le
    obtain ⟨⟨a,q⟩,hm,he⟩ := List.mem_map.mp
      (lengthCoverage l (List.mem_range.mpr (by omega)) (by omega) hl)
    change a=l at he
    subst a
    obtain ⟨hpr,hlo,hgraph,hgeom⟩ := lengthValues (l,q) hm
    have qp : q.Prime := checkedPrime hpr
    have eq : l-1+1=l := by omega
    have hn := length_target (k:=l-1) s.perfect Nat.prime_three qp (qp.odd_of_ne_two (by omega))
      (by simpa only [eq] using hgeom) (by simpa only [eq] using hdiv)
    exact graph_sound s graph graphValid q hgraph (Nat.dvd_of_mem_primeFactors hn)

end OddPerfect.FiveThirds
