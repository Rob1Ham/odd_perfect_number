module

public import OddPerfect.FiveThirdsNearIndex
import all OddPerfect.FiveThirdsArbitraryModulus
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Deficient seeds with maximal ordinary split-square supply at three

BRANCH_MAP: ROOT. Closure argument: Refute a uniform positive index gap even
when all but one of the required copies of three come from ordinary split
squares, the supplier length is coprime to three, and every prescribed finite
balance congruence holds.
-/

public section
namespace OddPerfect.FiveThirds
open Finset ArithmeticFunction

private theorem thin_split_squares {m : ℕ} (hm : m≠0) (B n : ℕ) {I T : ℚ}
    (pos : 0<I) (under : I<T) :
    ∃ S : Finset ℕ, S.card=n ∧ (∀ q∈S,q.Prime ∧ B<q ∧ q≡1 [MOD m]) ∧
      I*(∏ q∈S,componentAbundancy q 2)<T := by
  induction n with
  | zero => exact ⟨∅,rfl,by simp,by simpa using under⟩
  | succ n ih =>
    obtain ⟨S,num,props,defic⟩ := ih
    let J := I*(∏ q∈S,componentAbundancy q 2)
    have jpos : 0<J := mul_pos pos (prod_pos (fun q _ => zero_lt_one.trans_le (one_le_componentAbundancy q 2)))
    have gap : 0<T-J := sub_pos.mpr defic
    obtain ⟨K,kb⟩ := exists_nat_gt (T/(T-J))
    obtain ⟨q,qp,cut,qm⟩ := Nat.exists_prime_gt_modEq_one (max K (max B (S.sup id))) hm
    have gk : K<q := lt_of_le_of_lt (le_max_left _ _) cut
    have gb : max B (S.sup id)<q := lt_of_le_of_lt (le_max_right _ _) cut
    have gB := (le_max_left B (S.sup id)).trans_lt gb
    have fresh : q∉S := fun h => (not_lt_of_ge (Finset.le_sup (f:=id) h)) ((le_max_right _ _).trans_lt gb)
    refine ⟨insert q S,by rw [card_insert_of_notMem fresh,num],?_,?_⟩
    · intro r hr
      rcases mem_insert.mp hr with rfl|mem
      · exact ⟨qp,gB,qm⟩
      · exact props r mem
    · have gq : T < (q:ℚ)*(T-J) := (div_lt_iff₀ gap).mp (kb.trans (by exact_mod_cast gk))
      have den : 0<(q:ℚ)-1 := sub_pos.mpr (by exact_mod_cast qp.one_lt)
      have target : J*((q:ℚ)/((q:ℚ)-1))<T := by
        rw [←mul_div_assoc,div_lt_iff₀ den]; linarith only [gq]
      calc
        I*(∏r∈insert q S,componentAbundancy r 2)=J*componentAbundancy q 2 := by
          rw [prod_insert fresh]; dsimp only [J]; ring
        _ < _ := (mul_lt_mul_of_pos_left (componentAbundancy_lt_limit qp.one_lt 2) jpos).trans target

/-- Each split square contributes exactly one power of three and leaves
unit one at the prescribed modulus after that factor has been removed. -/
theorem split_square_sigma_product {m : ℕ} (S : Finset ℕ)
    (hp : ∀ q∈S,q.Prime ∧ q≡1 [MOD 3*m]) :
    ∃ v : ℕ, (∏ q∈S,sigma 1 (q^2))=3^S.card*v ∧ v≡1 [MOD m] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp,Nat.ModEq.refl _⟩
  | @insert q S fresh ih =>
    obtain ⟨v,eq,res⟩ := ih (fun r hr => hp r (mem_insert_of_mem hr))
    obtain ⟨prime,qm⟩ := hp q (mem_insert_self ..)
    have qs : sigma 1 (q^2) ≡ 3 [MOD 3*m] := sigma_modEq_of_one prime qm 2
    have dv : 3∣sigma 1 (q^2) := (qs.dvd_iff (dvd_mul_right 3 m)).mpr dvd_rfl
    obtain ⟨b,hb⟩ := dv
    have bm : b≡1 [MOD m] := by
      rw [hb] at qs
      exact Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ)≠0) (by simpa using qs)
    refine ⟨b*v,?_,by simpa using bm.mul res⟩
    rw [prod_insert fresh,eq,hb,card_insert_of_notMem fresh,pow_succ]; ring

/-- A deficient seed in which the ordinary split-square primes have
cardinality e−1 and the other high prime has length 5k coprime to three. -/
structure MaximalSplitSeed (M B e p f k : ℕ) (S : Finset ℕ) : Prop where
  lengthPrime : (e+1).Prime
  exponentLarge : B<e
  threeHigh : 4≤e
  threeEven : Even e
  supplierPrime : p.Prime
  supplierLarge : 10000<p
  supplierMod : p≡1 [MOD 15]
  supplierHigh : 4≤f
  supplierEven : Even f
  lengthEq : f+1=5*k
  unitThree : k%3=1
  noFive : ¬5∣k
  count : S.card=e-1
  split : ∀ q∈S,q.Prime ∧ max (B+5) (3^e*p^f)<q ∧ q≡1 [MOD 3*((150*M)*3^(e+1))]
  balance : 3*sigma 1 (3^e*p^f*squareControlTail S)≡5*(3^e*p^f*squareControlTail S) [MOD (150*M)*3^(e+1)]
  deficient : (3^e*p^f*squareControlTail S).abundancyIndex<5/3

theorem exists_maximal_split_seed (M B : ℕ) (hM : 0<M) :
    ∃ (e p f k : ℕ) (S : Finset ℕ), MaximalSplitSeed M B e p f k S := by
  obtain ⟨l, hbig, hl⟩ := Nat.exists_infinite_primes (150*M+B+5)
  let e := l-1
  have leq : e+1=l := Nat.sub_add_cancel hl.pos
  have ep : 4≤e := by omega
  have eb : B<e := by omega
  have ee : Even e := Nat.even_iff.mpr (by have := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega)); omega)
  let A := sigma 1 (3^e)
  let n := (150*M)*3^(e+1)
  have ac : A.Coprime (150*M) := three_sum_coprime hl (by positivity) (by omega)
  have a3 : A.Coprime 3 := ac.coprime_dvd_right (show 3∣150*M by omega)
  have an : A.Coprime n := ac.mul_right (a3.pow_right _)
  have npos : 0<n := by dsimp [n]; positivity
  have nbound : 2≤n := by
    have := Nat.le_mul_of_pos_right (150*M) (pow_pos (by decide : 0<3) (e+1))
    dsimp [n]; omega
  obtain ⟨p, hp, pbound, pm⟩ := Nat.exists_prime_gt_modEq_one 10000 npos.ne'
  have h150 : 150∣n := dvd_trans (dvd_mul_right 150 M) (dvd_mul_right (150*M) _)
  have p15 := pm.of_dvd (dvd_trans (by decide : 15∣150) h150)
  obtain ⟨k, kb, hk⟩ := large_length (T:=1) nbound an 1
  have a3mod : A ≡ 1 [MOD 3] := by
    change sigma 1 (3^e) ≡ 1 [MOD 3]
    rw [sigma_one_apply_prime_pow Nat.prime_three,geom_sum_succ]
    simp [Nat.ModEq]
  have k3 : k%3=1 := by
    have h := hk.of_dvd (dvd_trans (by decide : 3∣150) h150)
    simpa [Nat.ModEq] using (a3mod.mul_right k).symm.trans h
  have ku (r : ℕ) (h2 : 1<r) (hr : r∣150) : ¬r∣k := by
    intro hk'
    have d := (hk.of_dvd (dvd_trans hr h150)).dvd_iff (dvd_refl r)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) h2) (d.mp (dvd_mul_of_dvd_right hk' A))
  let f := 5*k-1
  have lf : f+1=5*k := by dsimp [f]; omega
  have ff : 4≤f := by omega
  have ko := ku 2 (by decide) (by decide)
  have fe : Even f := Nat.even_iff.mpr (by omega)
  let u := 3^e*p^f
  have up : 0<u := Nat.mul_pos (by positivity) (pow_pos hp.pos f)
  have ip : 0<u.abundancyIndex := by
    rw [Nat.abundancyIndex,←sigma_one_apply]
    exact div_pos (by exact_mod_cast sigma_pos 1 u up.ne') (by exact_mod_cast up)
  have deficient : u.abundancyIndex<5/3 := by
    change (3^e*p^f).abundancyIndex<5/3
    rw [index_prime_pair Nat.prime_three hp (by omega)]
    have h3 := componentAbundancy_lt_limit (by decide : 1<3) e
    have hp13 := (componentAbundancy_antitone (by decide : 0<13) (by omega : 13≤p) f).trans_lt
      (componentAbundancy_lt_limit (by decide : 1<13) f)
    have h := mul_lt_mul_of_pos_right h3 (zero_lt_one.trans_le (one_le_componentAbundancy p f))
    norm_num at h hp13
    linarith
  obtain ⟨S,num,props,small⟩ := thin_split_squares (m:=3*n) (by positivity) (max (B+5) u) (e-1) ip deficient
  have pr (q : ℕ) (hq : q∈S) := (props q hq).1
  have fresh (q : ℕ) (hq : q∈S) : ¬q∣u :=
    Nat.not_dvd_of_pos_of_lt up ((le_max_right _ _).trans_lt (props q hq).2.1)
  refine ⟨e,p,f,k,S,⟨leq ▸ hl,eb,ep,ee,hp,pbound,p15,ff,fe,lf,k3,ku 5 (by decide) (by decide),
    num,props,?_,?_⟩⟩
  · obtain ⟨v,eq,vm⟩ := split_square_sigma_product S (fun q hq => ⟨pr q hq,(props q hq).2.2⟩)
    have cop := ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_left e |>.pow_right f
    have us : sigma 1 u=A*sigma 1 (p^f) := isMultiplicative_sigma.map_mul_of_coprime cop
    have um : u≡3^e [MOD n] := by simpa [u] using (pm.pow f).mul_left (3^e)
    have tm : squareControlTail S≡1 [MOD n] := by
      apply Nat.ModEq.prod_one
      intro q hq
      simpa using (((props q hq).2.2.of_dvd (dvd_mul_left n 3)).pow 2)
    have ps : sigma 1 (p^f)≡5*k [MOD n] := lf ▸ sigma_modEq_of_one hp pm f
    have sig := squareControl_sigma pr fresh
    have fac : 3*3^(e-1)=3^e := by conv_rhs => rw [←Nat.sub_add_cancel (show 1≤e by omega),pow_succ,mul_comm]
    change 3*sigma 1 (u*squareControlTail S)≡5*(u*squareControlTail S) [MOD n]
    rw [sig,us,eq,num]
    calc
      _ ≡ 3*((A*(5*k))*(3^(e-1)*1)) [MOD n] :=
        ((ps.mul_left A).mul (vm.mul_left (3^(e-1)))).mul_left 3
      _ = 5*(3*3^(e-1))*(A*k) := by ring
      _ ≡ 5*3^e [MOD n] := by rw [fac]; simpa using hk.mul_left (5*3^e)
      _ ≡ 5*(u*squareControlTail S) [MOD n] := by simpa using (um.mul tm).symm.mul_left 5
  · change (u*squareControlTail S).abundancyIndex<5/3
    rw [squareControl_index pr fresh]
    exact small

end OddPerfect.FiveThirds
