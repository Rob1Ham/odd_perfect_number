module

public import OddPerfect.FiveThirdsCofactor
public import OddPerfect.IndexSupport
public import OddPerfect.FiveThirdsThreeAdicSupport
import all OddPerfect.FiveThirdsHigherThirteenSplit
import all OddPerfect.FiveThirdsSixtyOneLengths

/-!
# The parity of exponent lengths with negative three-free residue

Exclude the entire five-thirds family whose split components all have exponent
lengths with 3-free part one modulo three.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private abbrev G (q m : ℕ) := ∑ i∈range m,q^i
private abbrev U (n : ℕ) : ZMod 3 := (ordCompl[3] n : ℕ)

private theorem U_mul (a b : ℕ) : U (a*b)=U a*U b := by simp only [U,Nat.ordCompl_mul,Nat.cast_mul]

private theorem U_coprime {n : ℕ} (hn : ¬3∣n) : U n=(n : ZMod 3) := by
  simp only [U,(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_three).mpr (Or.inr hn)]

private theorem U_triple {y : ℕ} (hc : y≡1 [MOD 3]) : U (1+y+y^2)=1 := by
  let k := y/3
  have e : y=3*k+1 := by dsimp [k]; change y%3=1 at hc; omega
  have eq : 1+y+y^2=3*(3*k^2+3*k+1) := by rw [e]; ring
  have cop : ¬3∣3*k^2+3*k+1 := by omega
  rw [eq,U_mul,U_coprime cop,show U 3=1 by decide +kernel]
  push_cast
  rw [show (3:ZMod 3)=0 by decide]
  ring

private theorem geom_add (q a b : ℕ) : G q (a+b)=G q a+q^a*G q b := by
  simp only [G,sum_range_add,pow_add,mul_sum]

private theorem geom_thrice (q m : ℕ) : G q (3*m)=G q m*(1+q^m+(q^m)^2) := by
  rw [show 3*m=m+m+m by omega,geom_add,geom_add,pow_add]
  ring

private theorem geom_unit {q b : ℕ} (hq : q≡1 [MOD 3]) (hb : ¬3∣b) (a : ℕ) :
    U (G q (3^a*b))=(b : ZMod 3) := by
  induction a with
  | zero =>
    simp only [pow_zero,one_mul]
    have q1 : (q:ZMod 3)=1 := by simpa using (ZMod.natCast_eq_natCast_iff q 1 3).mpr hq
    have eq : (G q b : ZMod 3)=b := by simp [G,Nat.cast_sum,q1]
    have out : ¬3∣G q b := by
      intro dvd
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
      exact hb ((ZMod.natCast_eq_zero_iff _ _).mp (eq.symm.trans z))
    exact (U_coprime out).trans eq
  | succ a ih =>
    have e : 3^(a+1)*b=3*(3^a*b) := by rw [pow_succ]; ring
    rw [e,geom_thrice,U_mul, U_triple (by simpa using hq.pow (3^a*b)),ih,mul_one]

/-- At a prime one modulo three, stripping all factors of three from the
divisor sum leaves the same residue as stripping them from the length. -/
theorem split_sigma_three_free {q e : ℕ} (hp : q.Prime) (hq : q%3=1) :
    ordCompl[3] (sigma 1 (q^e)) ≡ ordCompl[3] (e+1) [MOD 3] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [sigma_one_apply_prime_pow hp]
  change U (G q (e+1))=_
  have hc := geom_unit hq (Nat.not_dvd_ordCompl Nat.prime_three (Nat.succ_ne_zero e)) ((e+1).factorization 3)
  rwa [show 3^((e+1).factorization 3)*ordCompl[3] (e+1)=e+1 from Nat.ordProj_mul_ordCompl_eq_self _ _] at hc

private theorem nonsplit_unit {p e : ℕ} (hp : p.Prime) (ne : p%3≠1) (ev : Even e) :
    U (sigma 1 (p^e))=1 := by
  have eq : sigma 1 (p^e)≡1 [MOD 3] := by
    by_cases three : 3∣p
    · have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp three
      subst p
      exact sigma_prime_pow_mod_self Nat.prime_three e
    · exact component_two_mod_three hp (by omega) ev
  have nd : ¬3∣sigma 1 (p^e) := by change sigma 1 (p^e)%3=1 at eq; omega
  rw [U_coprime nd]
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq

/-- The number of split prime components with three-free length two modulo
three is odd for every positive solution of the five-thirds equation. -/
theorem five_thirds_unit_length_odd {d : ℕ} (hd : 0<d) (bal : 3*sigma 1 d=5*d) :
    Odd ((d.primeFactors.filter fun q => q%3=1 ∧ (ordCompl[3] (d.factorization q+1))%3=2).card) := by
  obtain ⟨_,sq,_⟩ := FiveThirdsCofactor.witness_shape hd bal
  have dsq : U d = 1 := by
    obtain ⟨a,ea⟩ := sq
    have an : a≠0 := by rintro rfl; simp_all
    have hcop := Nat.not_dvd_ordCompl Nat.prime_three an
    have hn : U a≠0 := fun z => hcop ((ZMod.natCast_eq_zero_iff _ _).mp z)
    rw [ea,U_mul]
    exact (by decide : ∀ t : ZMod 3,t≠0 → t*t=1) _ hn
  have units := congrArg U bal
  rw [U_mul,U_mul,show U 3=1 by decide +kernel,show U 5=-1 by decide +kernel,dsq,one_mul,mul_one] at units
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ hd.ne'] at units
  change U (∏ q∈d.primeFactors,sigma 1 (q^d.factorization q))=-1 at units
  simp only [U,ordCompl_finset_prod,Nat.cast_prod] at units
  have each (q : ℕ) (hq : q∈d.primeFactors) : U (sigma 1 (q^d.factorization q))=
      (if q%3=1 ∧ (ordCompl[3] (d.factorization q+1))%3=2 then -1 else 1) := by
    have pr := Nat.prime_of_mem_primeFactors hq
    by_cases split : q%3=1
    · have unit := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (split_sigma_three_free pr split (e:=d.factorization q))
      have non0 := Nat.not_dvd_ordCompl Nat.prime_three (Nat.succ_ne_zero (d.factorization q))
      let b := ordCompl[3] (d.factorization q+1)
      change U (sigma 1 (q^d.factorization q))=(b:ZMod 3) at unit
      change ¬3∣b at non0
      change U (sigma 1 (q^d.factorization q))=if q%3=1 ∧ b%3=2 then -1 else 1
      by_cases b2 : b%3=2
      · have eq : (b:ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff b 2 3).mpr b2
        exact unit.trans (by rw [eq]; simp [split,b2]; decide)
      · have b1 : b%3=1 := by omega
        have eq : (b:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff b 1 3).mpr b1
        simpa [split,b2] using unit.trans eq
    · simpa [split] using nonsplit_unit pr split (Nat.isSquare_iff_even_factorization.mp sq q pr)
  have parity : (-1:ZMod 3)^((d.primeFactors.filter fun q => q%3=1 ∧ (ordCompl[3] (d.factorization q+1))%3=2).card)=-1 := by
    calc
      _ = ∏ q∈d.primeFactors, (if q%3=1 ∧ (ordCompl[3] (d.factorization q+1))%3=2 then (-1:ZMod 3) else 1) := by
        rw [←prod_filter]
        simp
      _ = ∏ q∈d.primeFactors,U (sigma 1 (q^d.factorization q)) := (prod_congr rfl each).symm
      _ = -1 := units
  exact (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1:ZMod 3)≠1)).mp parity


private theorem two_residue_factor {n : ℕ} (hr : n%3=2) : ∃ t∈n.primeFactors, t%3=2 := by
  by_contra! all
  have nz : n≠0 := by omega
  have residue (t : ℕ) (ht : t∈n.primeFactors) : (t:ZMod 3)=1 := by
    have nd : ¬3∣t := fun h => (by omega : ¬3∣n) (h.trans (Nat.dvd_of_mem_primeFactors ht))
    have not2 := all t ht
    exact (ZMod.natCast_eq_natCast_iff t 1 3).mpr (by change t%3=1; omega)
  have prod : (n:ZMod 3)=1 := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization nz]
    push_cast
    exact prod_eq_one (fun t ht => by rw [residue t ht,one_pow])
  have one := (ZMod.natCast_eq_natCast_iff n 1 3).mp (by simpa using prod)
  change n%3=1 at one
  omega

/-- A split component of exponent at least four has length divisible by a
prime at least five congruent to two modulo three. -/
theorem five_thirds_unit_length_witness {d : ℕ} (hd : 0<d) (bal : 3*sigma 1 d=5*d) :
    ∃ q∈d.primeFactors, q%3=1 ∧ 4≤d.factorization q ∧ (ordCompl[3] (d.factorization q+1))%3=2
      ∧ ∃ t : ℕ,t.Prime ∧ 5≤t ∧ t%3=2 ∧ t∣d.factorization q+1 := by
  obtain ⟨_,sq,_⟩ := FiveThirdsCofactor.witness_shape hd bal
  obtain ⟨j,par⟩ := five_thirds_unit_length_odd hd bal
  have posCard : 0<(d.primeFactors.filter fun q => q%3=1 ∧
      (ordCompl[3] (d.factorization q+1))%3=2).card := by rw [par]; exact Nat.succ_pos _
  obtain ⟨q,hq⟩ := Finset.card_pos.mp posCard
  obtain ⟨qm,split,unit⟩ := mem_filter.mp hq
  have pr := Nat.prime_of_mem_primeFactors qm
  have ev := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp sq q pr)
  have pos := pr.factorization_pos_of_dvd hd.ne' (Nat.dvd_of_mem_primeFactors qm)
  have notTwo : d.factorization q≠2 := by
    intro e
    rw [e] at unit
    exact (by decide +kernel : ¬(ordCompl[3] (2+1))%3=2) unit
  obtain ⟨t,member,tmod⟩ := two_residue_factor unit
  have prime := Nat.prime_of_mem_primeFactors member
  have tdvd := (Nat.dvd_of_mem_primeFactors member).trans (Nat.ordCompl_dvd _ 3)
  have not2 : t≠2 := by rintro rfl; omega
  exact ⟨q,qm,split,by omega,unit,t,prime,by have := prime.one_lt; omega,tmod,tdvd⟩

/-- With 3 at exponent at least four and a cap of two prime fourth powers, the
supplier of five is precisely the other high prime. It has residue one modulo
15 and its three-free length has residue two modulo three. -/
theorem two_high_split_supplier_of_exact_five {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : 4≤N.factorization 3)
    (cap : (N.primeFactors.filter fun p => 4≤N.factorization p).card≤2) :
    ∃ p∈N.primeFactors, p%15=1 ∧ 5∣N.factorization p+1 ∧
      (ordCompl[3] (N.factorization p+1))%3=2 ∧
      (N.primeFactors.filter fun q => 4≤N.factorization q)={3,p} := by
  let d := ordCompl[5] N
  have hd : 0<d := Nat.ordCompl_pos 5 hN.2.ne'
  have no5 : ¬5∣d := Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) hN.2.ne'
  have eq : 5*d=N := by
    have x := Nat.ordProj_mul_ordCompl_eq_self N 5
    change 5^N.factorization 5*d=N at x
    simpa only [h5,pow_one] using x
  have bal := (FiveThirdsCofactor.weiner_iff hd).mpr ⟨eq ▸ ho,eq ▸ hN,no5⟩
  obtain ⟨q,qm,q3,high,unit,_⟩ := five_thirds_unit_length_witness hd bal
  have q5 : q≠5 := by omega
  have v : d.factorization q=N.factorization q := by
    change (ordCompl[5] N).factorization q=N.factorization q
    rw [Nat.factorization_ordCompl,Finsupp.erase_ne q5]
  rw [v] at high unit
  have qN := Nat.primeFactors_mono (Nat.ordCompl_dvd N 5) hN.2.ne' qm
  obtain ⟨p,pm,p5,plen,ph⟩ := supplier ho hN h5
  have p3 : p≠3 := by omega
  have m3 : 3∈N.primeFactors := Finsupp.mem_support_iff.mpr (by change N.factorization 3≠0; omega)
  let H := N.primeFactors.filter fun z => 4≤N.factorization z
  have sub : ({3,p}:Finset ℕ)⊆H := insert_subset (mem_filter.mpr ⟨m3,h3⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨pm,ph⟩))
  have count : ({3,p}:Finset ℕ).card=2 := by simp [Ne.symm p3]
  have set : H={3,p} := (eq_of_subset_of_card_le sub (cap.trans count.ge)).symm
  have qh : q∈H := mem_filter.mpr ⟨qN,high⟩
  rw [set] at qh
  have qp : q=p := mem_singleton.mp ((mem_insert.mp qh).resolve_left (by omega))
  subst q
  exact ⟨p,pm,by omega,plen,unit,set⟩

end OddPerfect.FiveThirds
