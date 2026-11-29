module

public import Mathlib.Data.Nat.Prime.Defs
import all OddPerfect.FiveThirdsSparseSupplierCertificate
import Mathlib.Data.List.Prime

/-!
# Finite fifth-block exclusions with variable exponent at 13

BRANCH_MAP: ROOT. Rule out every odd perfect number with exact 5 and 3² and
fewer than three distinct prime fourth powers, without a condition on the
exponent at 13. In this finite step a small supplier, a small split prime,
or a small inert square sending to the split prime puts the supplier in a
list of 46 possibilities. Each fifth block forces a value of the split prime
whose square divisor sum misses the required supplier.
-/

public section

namespace OddPerfect.FiveThirds

namespace HigherThirteenFinite

open SparseSupplier

private def G (n : ℕ) := n^2+n+1
private def fifth (n : ℕ) := n^4+n^3+n^2+n+1

private def sieve : Sieve := ⟨939629936031637796956593544615815907397417247016485430961030433843849545400278575257565578039426282340991431563145157979244881144108184904777936449, 1464332737753956191675190980304473231713010797693083835419267255925405476232578227001990664652393218113380598335995454640115192787, sharedSieve.rough⟩

private def bank : Bank := (.node 193091463181 (10,[(2,2),(3,2),(5,1),(7,1),(11,1),(13931563,1)]) (.node 162433359941 (3,[(2,2),(5,1),(257,1),(2663,1),(11867,1)]) (.node 26136721201 (13,[(2,4),(3,1),(5,2),(1193,1),(18257,1)]) .nil .nil) .nil) (.node 4126364997061 (7,[(2,2),(3,1),(5,1),(71,1),(968630281,1)]) (.node 416450882401 (41,[(2,5),(3,1),(5,2),(7,2),(3541249,1)]) .nil .nil) .nil))

private def inertRows : List (ℕ×List ℕ) := [
  (11,[7,19]),
  (17,[307]),
  (23,[7,79]),
  (29,[13,67]),
  (41,[1723]),
  (47,[37,61]),
  (53,[7,409]),
  (59,[3541]),
  (71,[5113]),
  (83,[19,367]),
  (89,[8011]),
  (101,[10303]),
  (107,[7,13,127]),
  (113,[13,991]),
  (131,[17293]),
  (137,[7,37,73]),
  (149,[7,31,103]),
  (167,[28057]),
  (173,[30103]),
  (179,[7,4603]),
  (191,[7,13,13,31]),
  (197,[19,2053])]

private def splitRows : List (ℕ×List ℕ) := [
  (7,[3,19]),
  (19,[3,127]),
  (31,[3,331]),
  (37,[3,7,67]),
  (43,[3,631]),
  (61,[3,13,97]),
  (67,[3,7,7,31]),
  (73,[3,1801]),
  (79,[3,7,7,43]),
  (97,[3,3169]),
  (103,[3,3571]),
  (109,[3,7,571]),
  (127,[3,5419]),
  (139,[3,13,499]),
  (151,[3,7,1093]),
  (157,[3,8269]),
  (163,[3,7,19,67]),
  (181,[3,79,139]),
  (193,[3,7,1783]),
  (199,[3,13267]),
  (307,[3,43,733]),
  (367,[3,13,3463]),
  (409,[3,55897]),
  (991,[3,7,13,13,277]),
  (1723,[3,990151]),
  (2053,[3,7,157,1279]),
  (3541,[3,19,19,37,313]),
  (4603,[3,7,1009153]),
  (5113,[3,8715961]),
  (8011,[3,13,1645747]),
  (10303,[3,5827,6073]),
  (17293,[3,13,7668337]),
  (28057,[3,13,20185213]),
  (30103,[3,19,307,51787])]

private def witnesses : List (ℕ×ℕ×ℕ) := [
  (31,11,7), (61,131,17293), (151,104670301,104670301), (181,11,7),
  (211,1361,142591), (241,61,61), (271,251,43), (331,37861,37861),
  (421,11,7), (541,101,10303), (571,1831,1831), (601,26136721201,26136721201),
  (631,11,7), (661,165811,165811), (691,11,7), (751,11,7),
  (811,6781,6781), (991,193091463181,193091463181), (1021,11,7), (1051,71,5113),
  (1171,11,7), (1201,416450882401,416450882401), (1231,3491,12190573), (1291,11,7),
  (1321,211,211), (1381,811,811), (1471,461,373), (1531,691,691),
  (1621,11,7), (1741,11,7), (1801,101,10303), (1831,11,7),
  (1861,41,1723), (1951,11,7), (2011,11,7), (2131,4126364997061,4126364997061),
  (2161,11,7), (2221,271241,46549), (2251,41,1723), (2281,11,7),
  (2311,2591,19), (2341,11,7), (2371,77551,77551), (3571,101,10303),
  (990151,131,17293), (8715961,162433359941,3433)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem sieveValid : sieve.Valid := ⟨by decide +kernel,by decide +kernel,sieve_valid.rough⟩

private theorem bankValid : bank.every (rowCheck sieve bank)=true := by decide +kernel

private def pKeys := witnesses.map Prod.fst
private def rKeys := splitRows.map Prod.fst
private def xKeys := inertRows.map Prod.fst

private def certified (z : ℕ×List ℕ) : Prop :=
  z.2.prod=G z.1 ∧ ∀ q∈z.2, known sieve bank q=true

private instance (z : ℕ×List ℕ) : Decidable (certified z) := by unfold certified; infer_instance

private theorem prime_factor_in_row {z : ℕ×List ℕ} (hz : certified z) {q : ℕ}
    (hq : q.Prime) (hd : q∣G z.1) : q∈z.2 := by
  rw [←hz.1] at hd
  obtain ⟨f,hf,hqf⟩ := hq.prime.dvd_prod_iff.mp hd
  exact (Nat.prime_dvd_prime_iff_eq hq (known_sound sieveValid bankValid f (hz.2 f hf))).mp hqf ▸ hf

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small_progression : ∀ i∈List.range 84,
    let p := 1+30*i
    p=1 ∨ p∈pKeys ∨ ∃ d∈List.range 51, 2≤d ∧ d<p ∧ d∣p := by decide +kernel

private theorem small_p (p : ℕ) (hmax : p<2500) (h15 : p%15=1) (hp : p.Prime) : p∈pKeys := by
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have eq : 1+30*(p/30)=p := by omega
  have h := small_progression (p/30) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [eq] at h
  rcases h with he|mem|⟨d,_,hd,hl,dvd⟩
  · exact (hp.ne_one he).elim
  · exact mem
  · exact (Nat.not_prime_of_dvd_of_lt dvd hd hl hp).elim
private theorem small_r : ∀ r∈List.range 201, r%3=1 → r≠13 → r.Prime → r∈rKeys := by decide +kernel
private theorem small_x : ∀ x∈List.range 201, 7≤x → x%3=2 → x.Prime → x∈xKeys := by decide +kernel

set_option maxRecDepth 20000 in
private theorem inert_valid : ∀ z∈inertRows, certified z ∧ ∀ r∈z.2, r≠13 → r∈rKeys := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem split_valid : ∀ z∈splitRows, certified z ∧ ∀ p∈z.2, p%15=1 → p∈pKeys := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem witness_valid : ∀ z∈witnesses,
    known sieve bank z.2.1=true ∧ z.2.1≠5 ∧ z.2.1∣fifth z.1 ∧ ¬z.1∣G z.2.2 ∧
    (if z.2.1%3=1 then z.2.1=z.2.2 else known sieve bank z.2.2=true ∧
      z.2.2∣G z.2.1 ∧ z.2.2≠13 ∧ z.2.2≠z.1) := by decide +kernel

private theorem p_in_table {p r : ℕ} (hp : p.Prime) (hp15 : p%15=1)
    (hr : r.Prime) (hr3 : r%3=1) (hr13 : r≠13) (hpr : p∣G r)
    (small : p<2500 ∨ r≤200 ∨ ∃ x : ℕ, x.Prime ∧ 7≤x ∧ x≤200 ∧ x%3=2 ∧ r∣G x) :
    p∈pKeys := by
  rcases small with hsmall | rest
  · exact small_p p hsmall hp15 hp
  have rkey : r∈rKeys := by
    rcases rest with hsmall|⟨x,hx,hlo,hhi,hres,hd⟩
    · exact small_r r (List.mem_range.mpr (by omega)) hr3 hr13 hr
    · have key := small_x x (List.mem_range.mpr (by omega)) hlo hres hx
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp key
      exact (inert_valid z hz).2 _ (prime_factor_in_row (inert_valid z hz).1 hr (eq ▸ hd)) hr13
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp rkey
  exact (split_valid z hz).2 _ (prime_factor_in_row (split_valid z hz).1 hp (eq ▸ hpr)) hp15

end HigherThirteenFinite

open HigherThirteenFinite in
/-- Each of the three finite alternatives contradicts the fifth-block
and square-output conditions on p and r. -/
theorem higher_thirteen_finite_impossible {p r : ℕ} (hp : p.Prime) (hp15 : p%15=1)
    (hr : r.Prime) (hr3 : r%3=1) (hr13 : r≠13) (hpr : p∣r^2+r+1)
    (small : p<2500 ∨ r≤200 ∨ ∃ x : ℕ, x.Prime ∧ 7≤x ∧ x≤200 ∧ x%3=2 ∧ r∣x^2+x+1)
    (hout : ∀ q : ℕ, q.Prime → q≠5 → q∣p^4+p^3+p^2+p+1 →
      (q%3=1 → q=r) ∧ (q%3≠1 → ∀ t : ℕ, t.Prime → t∣q^2+q+1 → t≠13 → t≠p → t=r)) : False := by
  obtain ⟨z,hz,e⟩ := List.mem_map.mp (p_in_table hp hp15 hr hr3 hr13 hpr small)
  obtain ⟨p',q,t⟩ := z
  change p'=p at e
  subst p'
  obtain ⟨hq,hq5,hqdiv,miss,step⟩ := witness_valid (p,q,t) hz
  have qinfo := hout q (SparseSupplier.known_sound sieveValid bankValid q hq) hq5 hqdiv
  have forced : t=r := by
    by_cases split : q%3=1
    · simp only [ite_eq_left split] at step
      exact step.symm.trans (qinfo.1 split)
    · simp only [ite_eq_right split] at step
      exact qinfo.2 split t (SparseSupplier.known_sound sieveValid bankValid t step.1)
        step.2.1 step.2.2.1 step.2.2.2
  exact miss (forced ▸ hpr)

end OddPerfect.FiveThirds
