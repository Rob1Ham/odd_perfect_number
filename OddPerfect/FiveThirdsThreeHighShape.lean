module

public import OddPerfect.FiveThirdsSixtyOneFourthLengthThree
public import OddPerfect.FiveThirdsIntervalInput
import all OddPerfect.FiveThirdsSixtyOneFourLarge
import all OddPerfect.FiveThirdsIntervalInput
import all OddPerfect.FiveThirdsLengths
import OddPerfect.Euler

/-!
# Supports and divisor-sum factors with exactly three additional high exponents

BRANCH_MAP: ROOT, five-thirds with exact exponents 1,2,2,4 at 5,3,13,61.
The bounded high support leaves two choices for the named high prime beyond
21491 and the remaining unknown prime. Each additional square has restricted
divisor sum. The factors 13 and 61 can occur in at most four such outputs.
-/

public section

namespace OddPerfect.FiveThirds

open Finset ArithmeticFunction

/-- Exact fixed part of the 61-fourth branch. -/
@[expose] def threeHighPrefix : ℕ := 5*3^2*13^2*61^4

/-- The residual square bases used in the estimates, omitting the known 131
whether it is high or squared. -/
@[expose] def threeHighFree (u k h : ℕ) : Finset ℕ :=
  u.primeFactors \ {131,21491,k,h}

/-- Exact support data and balance used for the two three-high shapes. -/
structure ThreeHighShape (N u k h : ℕ) : Prop where
  positive : 0<u
  decomposition : N=threeHighPrefix*u
  coprime : threeHighPrefix.Coprime u
  balance : ResidualBalance u
  valuation : ∀ p∈u.primeFactors, u.factorization p=N.factorization p
  branch : (k=131 ∧ 4≤u.factorization 131) ∨ (k=17293 ∧ u.factorization 131=2)
  highSupport : (u.primeFactors.filter fun p => 4≤u.factorization p)={21491,k,h}
  hPrime : h.Prime
  hGe : 29≤h
  hNe : h≠131 ∧ h≠21491 ∧ h≠k
  kNe : k≠21491
  ordinary : ∀ x∈u.primeFactors, x∉({21491,k,h}:Finset ℕ) →
    u.factorization x=2 ∧ x%3=2
  lower : ∀ x∈u.primeFactors, 29≤x

private theorem prefix_factors : threeHighPrefix.primeFactors={3,5,13,61} := by
  rw [threeHighPrefix,Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_prime_pow (by decide) p61,
    Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 13),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_three,(by decide : Nat.Prime 5).primeFactors]
  decide

private theorem prefix_factorization : threeHighPrefix.factorization =
    Finsupp.single 5 1+Finsupp.single 3 2+Finsupp.single 13 2+Finsupp.single 61 4 := by
  rw [threeHighPrefix,Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide),p61.factorization_pow,
    (by decide : Nat.Prime 13).factorization_pow,Nat.prime_three.factorization_pow,(by decide : Nat.Prime 5).factorization]

private theorem prefix_sigma : sigma 1 threeHighPrefix=200929459770 := by
  have mult {a b x y : ℕ} (hc : Nat.Coprime a b) (ha : sigma 1 a=x) (hb : sigma 1 b=y) :
      sigma 1 (a*b)=x*y :=
    (isMultiplicative_sigma.map_mul_of_coprime hc).trans (congrArg₂ (·*·) ha hb)
  have val5 : sigma 1 5=6 := (sigma_one_apply 5).trans (by decide)
  have val3 : sigma 1 (3^2)=13 := (sigma_one_apply_prime_pow (i:=2) Nat.prime_three).trans (by decide)
  have val13 : sigma 1 (13^2)=183 := (sigma_one_apply_prime_pow (i:=2) (by decide : Nat.Prime 13)).trans (by decide)
  have val61 : sigma 1 (61^4)=5*131*21491 := (sigma_one_apply_prime_pow (i:=4) p61).trans (by decide)
  have m1 := mult (by decide : Nat.Coprime 5 (3^2)) val5 val3
  have m2 := mult (by decide : Nat.Coprime (5*3^2) (13^2)) m1 val13
  exact mult (by decide : Nat.Coprime (5*3^2*13^2) (61^4)) m2 val61

private theorem unitary_part {A N : ℕ} (hA : 0<A) (hN : 0<N)
    (v : ∀ p∈A.primeFactors, A.factorization p=N.factorization p) :
    ∃ u, 0<u ∧ N=A*u ∧ A.Coprime u := by
  have hd : A ∣ N := by
    apply (Nat.factorization_le_iff_dvd hA.ne' hN.ne').mp
    intro p
    by_cases hp : p∈A.primeFactors
    · exact (v p hp).le
    · have hz : A.factorization p=0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]
  obtain ⟨u,hu⟩ := hd
  have hu0 : 0<u := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hu
    exact hN.ne' hu
  refine ⟨u,hu0,hu,Nat.coprime_of_dvd ?_⟩
  intro p hp hpa hpu
  have he := v p (Nat.mem_primeFactors.mpr ⟨hp,hpa,hA.ne'⟩)
  rw [hu,Nat.factorization_mul hA.ne' hu0.ne',Finsupp.add_apply] at he
  have := hp.factorization_pos_of_dvd hu0.ne' hpu
  omega

private theorem fixed_balance {N A u : ℕ} (hN : N.Perfect) (hu : N=A*u) (hc : A.Coprime u) :
    sigma 1 A*sigma 1 u=2*(A*u) := by
  rw [←isMultiplicative_sigma.map_mul_of_coprime hc,←hu,sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN

private theorem residual_parts {N : ℕ} (hN : N.Perfect) (h5 : N.factorization 5=1)
    (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) (h61 : N.factorization 61=4) :
    ∃ u, 0<u ∧ N=threeHighPrefix*u ∧ threeHighPrefix.Coprime u ∧ ResidualBalance u := by
  have hval (p : ℕ) (hp : p∈threeHighPrefix.primeFactors) :
      threeHighPrefix.factorization p=N.factorization p := by
    rw [prefix_factors] at hp
    simp only [mem_insert,mem_singleton] at hp
    rw [prefix_factorization]
    rcases hp with rfl|rfl|rfl|rfl <;> simp [h3,h5,h13,h61]
  obtain ⟨u,hu0,hu,hc⟩ := unitary_part (by decide : 0<threeHighPrefix) hN.2 hval
  have hb : 200929459770*sigma 1 u=2*(105297620805*u) :=
    (congrArg (·*sigma 1 u) prefix_sigma.symm).trans (fixed_balance hN hu hc)
  refine ⟨u,hu0,hu,hc,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<71370)
  change 71370*((131*21491)*sigma 1 u)=71370*((13*61^3)*u)
  simpa only [←Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using hb

/-- Every odd perfect candidate with at most three extra high components
supplies positive residual data of one of the two shapes. -/
theorem exists_threeHighShape {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2)
    (h61 : N.factorization 61=4)
    (cap : (N.primeFactors.filter fun p => p∉({3,5,13,61}:Finset ℕ) ∧ 4≤N.factorization p).card≤3) :
    ∃ u k h, ThreeHighShape N u k h := by
  obtain ⟨u,hu,dec,hcop,bal⟩ := residual_parts hN h5 h3 h13 h61
  have ha0 : threeHighPrefix≠0 := by decide
  have hlow := fun p (hm : p∈u.primeFactors) => residual_prime_ge_twenty_nine hu.ne' bal hm
  have memres {p : ℕ} : p∈u.primeFactors ↔ p∈N.primeFactors ∧ p∉({3,5,13,61}:Finset ℕ) := by
    rw [dec,Nat.primeFactors_mul ha0 hu.ne',←prefix_factors,mem_union]
    constructor
    · intro hm
      exact ⟨Or.inr hm,fun hm' => disjoint_left.mp hcop.disjoint_primeFactors hm' hm⟩
    · rintro ⟨hp,ha⟩
      exact hp.resolve_left ha
  have val {p : ℕ} (hm : p∈u.primeFactors) : u.factorization p=N.factorization p := by
    have na : p∉threeHighPrefix.primeFactors := prefix_factors ▸ (memres.mp hm).2
    rw [dec,Nat.factorization_mul ha0 hu.ne',Finsupp.add_apply,
      show threeHighPrefix.factorization p=0 from Finsupp.notMem_support_iff.mp na,zero_add]
  have memhi {p : ℕ} : p∈(u.primeFactors.filter fun q => 4≤u.factorization q) ↔ p∈extra N := by
    constructor
    · intro hm
      obtain ⟨hu',hi⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨(memres.mp hu').1,(memres.mp hu').2,val hu' ▸ hi⟩
    · intro hm
      obtain ⟨hn,ha,hi⟩ := mem_filter.mp hm
      have hu' := memres.mpr ⟨hn,ha⟩
      exact mem_filter.mpr ⟨hu',by rwa [val hu']⟩
  have m131 := target hN p61 h61 p131 (by decide) (by decide)
  have m21491 := target hN p61 h61 p21491 (by decide) (by decide)
  have hu131 := memres.mpr ⟨m131,by decide⟩
  have h131val := val hu131
  have hi21491 := large_of_not_square ho hN h5 m21491 (by decide) (by
    intro he
    have hl : 3 ∣ N.factorization 21491+1 := by rw [he]
    have bad := sixty_one_four_three_length_four_further_large ho hN h5 h3 h13 h61 hl
    omega)
  obtain ⟨k,hk,hcase⟩ : ∃ k∈extra N,
      (k=131 ∧ 4≤u.factorization 131) ∨ (k=17293 ∧ u.factorization 131=2) := by
    by_cases hs : N.factorization 131=2
    · have hm := target hN p131 hs p17293 (by decide) (by decide)
      exact ⟨17293,split_large ho hN h5 h3 h13 hm (by decide) (by decide),Or.inr ⟨rfl,h131val.trans hs⟩⟩
    · have hh := large_of_not_square ho hN h5 m131 (by decide) hs
      exact ⟨131,hh,Or.inl ⟨rfl,(mem_filter.mp (memhi.mpr hh)).2⟩⟩
  have hkne : k≠21491 := by omega
  have hc2 : ({21491,k}:Finset ℕ).card=2 := by simp [hkne.symm]
  have lower := sixty_one_four_forces_three_further_large ho hN h5 h3 h13 h61
  change 3≤(extra N).card at lower
  change (extra N).card≤3 at cap
  obtain ⟨h,hm,hn⟩ := exists_mem_notMem_of_card_lt_card (show ({21491,k}:Finset ℕ).card < (extra N).card by omega)
  simp only [mem_insert,mem_singleton,not_or] at hn
  have hsub : ({21491,k,h}:Finset ℕ) ⊆ extra N := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hi21491,hk,hm⟩
  have hc3 : ({21491,k,h}:Finset ℕ).card=3 := by simp [hkne.symm,Ne.symm hn.1,Ne.symm hn.2]
  have hsup := eq_of_subset_of_card_le hsub (cap.trans hc3.ge)
  have htop : (u.primeFactors.filter fun p => 4≤u.factorization p)={21491,k,h} := by
    ext p
    rw [memhi,hsup]
  have hum := (mem_filter.mp (memhi.mpr hm)).1
  have hh4 := (mem_filter.mp (memhi.mpr hm)).2
  have hh131 : h≠131 := by rintro rfl; omega
  refine ⟨u,k,h,hu,dec,hcop,bal,fun p hp => val hp,hcase,htop,Nat.prime_of_mem_primeFactors hum,
    hlow h hum,⟨hh131,hn.1,hn.2⟩,hkne,?_,hlow⟩
  intro x hx haway
  have xn := memres.mp hx
  have xp := Nat.prime_of_mem_primeFactors hx
  have hpos := xp.factorization_pos_of_dvd hu.ne' (Nat.dvd_of_mem_primeFactors hx)
  have hev := Nat.even_iff.mp (even_away_five ho hN h5 (p:=x) (by intro hx5; subst x; exact xn.2 (by decide)))
  have hbelow : ¬4≤u.factorization x := fun he => haway (htop ▸ mem_filter.mpr ⟨hx,he⟩)
  have vx := val hx
  have he : u.factorization x=2 := by omega
  have hx13 : x≠13 := by have := hlow x hx; omega
  have hx1 : x%3≠1 := fun hr => hx13 ((thirteen_unique_one_mod_three_square hN h5 h3 h13).mp
    ⟨xn.1,vx ▸ he,hr⟩)
  have hx0 : ¬3∣x := fun hd => (by have := hlow x hx; omega : x≠3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three xp).mp hd).symm
  exact ⟨he,by omega⟩

/-- Every free base is squared and is two modulo three. -/
theorem ThreeHighShape.free_square {N u k h x : ℕ} (s : ThreeHighShape N u k h)
    (hx : x∈threeHighFree u k h) : u.factorization x=2 ∧ x%3=2 := by
  have ⟨hm,hn⟩ := mem_sdiff.mp hx
  exact s.ordinary x hm (fun he => hn (mem_insert_of_mem he))

private theorem free_sum {N u k h x : ℕ} (s : ThreeHighShape N u k h) (hx : x∈threeHighFree u k h) :
    sigma 1 (x^u.factorization x)=x^2+x+1 := by
  rw [(s.free_square hx).1,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hx).1)]
  simp [sum_range_succ,add_comm,add_left_comm,add_assoc]

private theorem free_sum_dvd {N u k h x : ℕ} (s : ThreeHighShape N u k h) (hx : x∈threeHighFree u k h) :
    x^2+x+1 ∣ sigma 1 u := by
  rw [←free_sum s hx]
  exact component_dvd_sigma s.positive.ne' (mem_sdiff.mp hx).1

private theorem factor_support {N u k h x q : ℕ} (s : ThreeHighShape N u k h)
    (hx : x∈threeHighFree u k h) (hm : q∈(x^2+x+1).primeFactors) :
    q=13 ∨ q=61 ∨ q=h ∨ (k=17293 ∧ q=17293) := by
  have hp := Nat.prime_of_mem_primeFactors hm
  have hd := Nat.dvd_of_mem_primeFactors hm
  have hprod : q ∣ (13*61^3)*u := s.balance ▸ (hd.trans (free_sum_dvd s hx)).trans (dvd_mul_left _ (131*21491))
  rcases hp.dvd_mul.mp hprod with ha|hu
  · rcases hp.dvd_mul.mp ha with h13|h61
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h13)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp p61).mp (hp.dvd_of_dvd_pow h61)))
  have hqu := Nat.mem_primeFactors.mpr ⟨hp,hu,s.positive.ne'⟩
  have low := s.lower q hqu
  have hres : q%3=1 := (prime_dvd_sq_add_self_add_one hp hd).resolve_left (by omega)
  have htop : q∈({21491,k,h}:Finset ℕ) := by
    by_contra hn
    have hh := (s.ordinary q hqu hn).2
    omega
  simp only [mem_insert,mem_singleton] at htop
  have hk := s.branch
  omega

/-- Exact valuation available across all free square outputs after the fixed prefix. -/
theorem ThreeHighShape.sigma_valuations {N u k h : ℕ} (s : ThreeHighShape N u k h) :
    (sigma 1 u).factorization 13=1 ∧ (sigma 1 u).factorization 61=3 := by
  have hz {q : ℕ} (hp : q.Prime) (hq : q=13 ∨ q=61) : u.factorization q=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact hp.coprime_iff_not_dvd.mp (s.coprime.coprime_dvd_left (by rcases hq with rfl|rfl <;> decide))
  have f (q : ℕ) := congrArg (fun z : ℕ => z.factorization q) s.balance
  have eval (q : ℕ) (hp : q.Prime) (hcase : q=13 ∨ q=61) :
      (sigma 1 u).factorization q=(13*61^3:ℕ).factorization q := by
    have v := f q
    rw [Nat.factorization_mul (by decide) (sigma_pos 1 _ s.positive.ne').ne',Finsupp.add_apply,
      Nat.factorization_mul (by decide) s.positive.ne',Finsupp.add_apply,hz hp hcase,add_zero,
      Nat.factorization_eq_zero_of_not_dvd (by rcases hcase with rfl|rfl <;> decide : ¬q ∣ 131*21491),
      zero_add] at v
    exact v
  constructor
  · rw [eval 13 (by decide) (Or.inl rfl)]; decide +kernel
  · rw [eval 61 p61 (Or.inr rfl)]; decide +kernel

/-- Every free square has the displayed output. The first branch has d=0 even
if the unidentified high prime itself is 17293. -/
theorem ThreeHighShape.square_grid {N u k h x : ℕ} (s : ThreeHighShape N u k h)
    (hx : x∈threeHighFree u k h) :
    ∃ i j c d : ℕ, i≤1 ∧ j≤3 ∧ (k=131 → d=0) ∧ x^2+x+1=13^i*61^j*h^c*17293^d := by
  let P := x^2+x+1
  let v := P.factorization
  have hP : P≠0 := Nat.succ_ne_zero _
  have hle := (Nat.factorization_le_iff_dvd hP (sigma_pos 1 _ s.positive.ne').ne').mpr (free_sum_dvd s hx)
  have h13 : v 13≤1 := (hle 13).trans s.sigma_valuations.1.le
  have h61 : v 61≤3 := (hle 61).trans s.sigma_valuations.2.le
  have subset_prod {T : Finset ℕ} (hs : P.primeFactors⊆T) : (∏ p∈T,p^v p)=P := by
    calc
      _ = ∏ p∈P.primeFactors,p^v p := by
        symm
        apply prod_subset hs
        intro p _ hn
        have hv : v p=0 := Finsupp.notMem_support_iff.mp hn
        simp [hv]
      _ = P := Nat.prod_factorization_pow_eq_self hP
  have ha : h≠13 := by have := s.hGe; omega
  have hb : h≠61 := by
    intro he
    have hh : h∈u.primeFactors := (mem_filter.mp (s.highSupport ▸ (show h∈({21491,k,h}:Finset ℕ) by simp))).1
    exact p61.coprime_iff_not_dvd.mp (s.coprime.coprime_dvd_left (by decide : 61∣threeHighPrefix))
      (he ▸ Nat.dvd_of_mem_primeFactors hh)
  rcases s.branch with ⟨hk,_⟩|⟨hk,_⟩
  · refine ⟨v 13,v 61,v h,0,h13,h61,fun _ => rfl,?_⟩
    have sp : P.primeFactors⊆{13,61,h} := by
      intro q hq
      simp only [mem_insert,mem_singleton]
      have out := factor_support s hx hq
      omega
    have calcP := subset_prod sp
    simpa [ha.symm,hb.symm,mul_assoc] using calcP.symm
  · refine ⟨v 13,v 61,v h,v 17293,h13,h61,by omega,?_⟩
    have sp : P.primeFactors⊆{13,61,h,17293} := by
      intro q hq
      simp only [mem_insert,mem_singleton]
      have out := factor_support s hx hq
      omega
    have hc : h≠17293 := by have := s.hNe.2.2; omega
    have calcP := subset_prod sp
    simpa [ha.symm,hb.symm,hc,mul_assoc] using calcP.symm

/-- Free squares whose output uses either of the two bounded prime factors. -/
@[expose] def threeHighExceptional (u k h : ℕ) : Finset ℕ :=
  (threeHighFree u k h).filter fun x => 13∣x^2+x+1 ∨ 61∣x^2+x+1

private theorem contributing_card {N u k h r : ℕ} (s : ThreeHighShape N u k h) (hr : r.Prime) :
    ((threeHighFree u k h).filter fun x => r∣x^2+x+1).card ≤ (sigma 1 u).factorization r := by
  let T := (threeHighFree u k h).filter fun x => r∣x^2+x+1
  let w (p : ℕ) := (sigma 1 (p^u.factorization p)).factorization r
  have hsum : (sigma 1 u).factorization r=∑ p∈u.primeFactors,w p := by
    rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ s.positive.ne']
    exact Nat.factorization_prod_apply (fun p (hp : p∈u.primeFactors) =>
      (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne')
  rw [hsum]
  calc
    T.card = ∑ _∈T,1 := by simp
    _ ≤ ∑ p∈T,w p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hx,hd⟩ := mem_filter.mp hp
      change 1≤(sigma 1 (p^u.factorization p)).factorization r
      rw [free_sum s hx]
      exact hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
    _ ≤ _ := sum_le_sum_of_subset (fun p hp => (mem_sdiff.mp (mem_filter.mp hp).1).1)

/-- At most four free squares can send a 13 or a 61, across all supports. -/
theorem ThreeHighShape.exceptional_card {N u k h : ℕ} (s : ThreeHighShape N u k h) :
    (threeHighExceptional u k h).card≤4 := by
  let F := threeHighFree u k h
  let a := F.filter fun x => 13∣x^2+x+1
  let b := F.filter fun x => 61∣x^2+x+1
  have sub : threeHighExceptional u k h⊆a∪b := by
    intro x hm
    obtain ⟨hx,hu|hu⟩ := mem_filter.mp hm
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hu⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hu⟩)
  have hA : a.card≤1 := (contributing_card s (by decide : Nat.Prime 13)).trans s.sigma_valuations.1.le
  have hB : b.card≤3 := (contributing_card s p61).trans s.sigma_valuations.2.le
  exact (card_le_card sub).trans ((card_union_le a b).trans (Nat.add_le_add hA hB))

/-- Outside the four exceptions the two-power grid has no factors 13 or 61. -/
theorem ThreeHighShape.regular_grid {N u k h x : ℕ} (s : ThreeHighShape N u k h)
    (hx : x∈threeHighFree u k h) (hn : x∉threeHighExceptional u k h) :
    ∃ c d : ℕ, (k=131 → d=0) ∧ x^2+x+1=h^c*17293^d := by
  obtain ⟨i,j,c,d,_,_,hv,hprod⟩ := s.square_grid hx
  have i0 : i=0 := by
    by_contra he
    apply hn (mem_filter.mpr ⟨hx,Or.inl ?_⟩)
    rw [hprod]
    exact (((dvd_pow_self 13 he).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have j0 : j=0 := by
    by_contra he
    apply hn (mem_filter.mpr ⟨hx,Or.inr ?_⟩)
    rw [hprod]
    exact (((dvd_pow_self 61 he).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  exact ⟨c,d,hv,by simpa [i0,j0] using hprod⟩

/-- Exact residual index as a product over the three high components, the
known square at 131 when present, and all remaining prime squares. -/
theorem ThreeHighShape.residual_product {N u k h : ℕ} (s : ThreeHighShape N u k h) :
    (if k=131 then 1 else componentAbundancy 131 2) *
      componentAbundancy 21491 (u.factorization 21491) *
      componentAbundancy k (u.factorization k) * componentAbundancy h (u.factorization h) *
      (∏ x∈threeHighFree u k h, componentAbundancy x 2) = (2950753/2815321 : ℚ) := by
  let f (p : ℕ) := componentAbundancy p (u.factorization p)
  let K : Finset ℕ := {131,21491,k,h}
  have hu131 := Nat.mem_primeFactors.mpr ⟨p131,(FiveThirdsCofactor.residual_forced_primes s.balance).1,s.positive.ne'⟩
  have sub : K⊆u.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hh
    · exact hu131
    · exact (mem_filter.mp (s.highSupport ▸ hh)).1
  have head : (∏ p∈K,f p) = (if k=131 then 1 else componentAbundancy 131 2) *
      f 21491 * f k * f h := by
    have hh := s.hNe
    rcases s.branch with ⟨rfl,_⟩|⟨rfl,he⟩
    · simp [K,Ne.symm hh.1,Ne.symm hh.2.1,mul_assoc,mul_comm]
    · have hf : f 131=componentAbundancy 131 2 := by simp [f,he]
      simp [K,Ne.symm hh.1,Ne.symm hh.2.1,Ne.symm hh.2.2,hf,mul_assoc,mul_comm,mul_left_comm]
  have tail : (∏ x∈threeHighFree u k h, componentAbundancy x 2) = ∏ x∈u.primeFactors \ K,f x := by
    apply prod_congr rfl
    intro x hx
    simp only [f,(s.free_square hx).1]
  change _*f 21491*f k*f h*_ = _
  rw [←head,tail,mul_comm,prod_sdiff sub]
  exact exact_product s.positive.ne' s.balance

end OddPerfect.FiveThirds
