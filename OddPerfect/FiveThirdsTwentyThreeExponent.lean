module

public import OddPerfect.FiveThirdsTwelveFixedFloor
public import OddPerfect.FiveThirdsLengthsThrough101
import OddPerfect.FiveThirdsLength191
import all OddPerfect.FiveThirdsFortyOneThreeLarge
import all OddPerfect.FiveThirdsFiftyTwo
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime

/-!
# Two exponent restrictions whenever the cofactor contains 23

BRANCH_MAP: A1. The fourth powers at 61 and 23 put every further cofactor
prime above 395. The published factors of 23^n-1 in Brent, Montgomery and
te Riele, Table 23−, exclude the prime length divisors below 31. The same
floor rules out the low exponent alternatives at 61, at any support size.
-/
public section
namespace OddPerfect.FiveThirds.TwentyThreeExponent
open ArithmeticFunction Finset

private theorem mem61 {v : ℕ} (hv : 0 < v) (h : 61*sigma 1 v=65*v) : 61 ∈ v.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨by decide,(FiveThirdsCofactor.cofactor_shape hv h).2.2.2,hv.ne'⟩

theorem cofactor_floor {v q : ℕ} (hv : 0<v) (h : 61*sigma 1 v=65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (m23 : 23 ∈ v.primeFactors)
    (mem : q ∈ v.primeFactors) (n23 : q ≠ 23) (n61 : q ≠ 61) : 401 ≤ q := by
  have cut : 395 < q := TwelveFixedFloor.additional_prime_gt_of_fourth_powers hv h hs
    {23,61} (insert_subset m23 (singleton_subset_iff.mpr (mem61 hv h))) mem
    (by simp [n23,n61]) (by decide +kernel)
  have res := (FortyOneThreeLarge.basic_residues hv h hs mem n61).1
  omega

private def rows : List (ℕ × ℕ) :=
  [(5,292561),(7,29),(11,11),(13,47691619),(17,103),(19,24939218613613),
   (23,831603031789),(29,233)]

set_option maxRecDepth 5000 in
private theorem prime_outputs : ∀ t ∈ rows, t.2.Prime := by
  simp only [rows,List.forall_mem_cons]
  refine ⟨?_,(by decide : Nat.Prime 29),(by decide : Nat.Prime 11),?_,
    (by norm_num : Nat.Prime 103),?_,?_,(by norm_num : Nat.Prime 233),by simp⟩
  · primality (cert := .witnesses [
      .lucas {root := 7, primeFactors := [2, 3, 5, 23, 53]}])
  · primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 3, 13, 137, 4463]},
      .lucas {root := 3, primeFactors := [2, 17]},
      .lucas {root := 5, primeFactors := [2, 23, 97]}])
  · primality (cert := .witnesses [
      .lucas {root := 6, primeFactors := [2, 3, 19, 11159, 9802181]},
      .lucas {root := 7, primeFactors := [2, 7, 797]},
      .lucas {root := 2, primeFactors := [2, 5, 173, 2833]},
      .lucas {root := 2, primeFactors := [2, 199]},
      .lucas {root := 2, primeFactors := [2, 43]},
      .lucas {root := 5, primeFactors := [2, 3, 59]},
      .lucas {root := 3, primeFactors := [2, 3, 11]}])
  · primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 3, 23, 83, 36301861]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 7, 47, 613]},
      .lucas {root := 2, primeFactors := [2, 3, 17]}])

private theorem cofactor_length {v : ℕ} (hv : 0<v) (h : 61*sigma 1 v=65*v)
    (hs : ∀ p ∈ v.primeFactors, p%3=1 → p=61) (m23 : 23 ∈ v.primeFactors)
    {l : ℕ} (lp : l.Prime) (len : l ∣ v.factorization 23+1) : 31 ≤ l := by
  by_contra! small
  have list : ∀ i : Fin 31, i.val.Prime → i.val=2 ∨ i.val=3 ∨ ∃ t ∈ rows, t.1=i.val := by
    decide +kernel
  rcases list ⟨l,small⟩ lp with two | three | ⟨t,rt,id⟩
  · change l=2 at two
    subst l
    have := cofactor_exponents_mod_six hv h hs m23
    omega
  · change l=3 at three
    subst l
    have := cofactor_exponents_mod_six hv h hs m23
    omega
  · obtain ⟨n,q⟩ := t
    change n=l at id
    subst n
    have data : ∀ r ∈ rows, r.2.Coprime 65 ∧ r.2 ≠ 23 ∧ r.2 ≠ 61 ∧
        (r.2<401 ∨ r.2%3=1) ∧ r.2 ∣ ∑ i ∈ range r.1, (23:ℕ)^i := by decide +kernel
    obtain ⟨cop,other,away,bad,factor⟩ := data _ rt
    have dvd : q ∣ sigma 1 (23^(l-1)) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 23),Nat.sub_add_cancel lp.pos]
      exact factor
    have dv := dvd.trans ((sigma_dvd_of_length_dvd (by decide : Nat.Prime 23) lp.pos len).trans
      (component_divides hv m23))
    have mq : q ∈ v.primeFactors := Nat.mem_primeFactors.mpr
      ⟨prime_outputs _ rt,cop.dvd_of_dvd_mul_left (h ▸ dvd_mul_of_dvd_right dv 61),hv.ne'⟩
    rcases bad with tiny | one
    · exact (cofactor_floor hv h hs m23 mq other away).not_gt tiny
    · exact away (hs q mq one)

/-- At every two-residue witness containing 23, all prime divisors of its
exponent length are at least 31. In particular 23^30 and 61^106 divide d. -/
theorem witness_exponents {d : ℕ} (hd : 0 < d) (h : 3*sigma 1 d=5*d)
    (hc : (d.primeFactors.filter (fun p => p%3=1)).card ≤ 2) (d23 : 23 ∣ d) :
    (∀ l : ℕ, l.Prime → l ∣ d.factorization 23+1 → 31 ≤ l) ∧
      30 ≤ d.factorization 23 ∧ 106 ≤ d.factorization 61 := by
  obtain ⟨v,dec,hv,bal,hs,e61⟩ := two_prime_witness_cofactor_at_sixty_one hd h hc
  have m23 : 23 ∈ v.primeFactors := by
    rw [dec] at d23
    exact Nat.mem_primeFactors.mpr ⟨by decide,((by decide : Nat.Prime 23).dvd_mul.mp d23).resolve_left
      (by decide),hv.ne'⟩
  have e23 : d.factorization 23=v.factorization 23 := by
    rw [dec,Nat.factorization_mul (by decide) hv.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬23 ∣ 3^2*13^2),zero_add]
  rw [e61,e23]
  have all := fun (l : ℕ) (p : l.Prime) len => cofactor_length hv bal hs m23 p len
  refine ⟨all,?_,?_⟩
  · have pos := (by decide : Nat.Prime 23).factorization_pos_of_dvd hv.ne' (Nat.dvd_of_mem_primeFactors m23)
    obtain ⟨l,lp,ld⟩ := Nat.exists_prime_and_dvd (n:=v.factorization 23+1) (by omega)
    have := all l lp ld
    have := Nat.le_of_dvd (Nat.succ_pos _) ld
    omega
  · have forbid {n q : ℕ} (qn : q.Prime) (away : q≠23 ∧ q≠61 ∧ q<401)
        (cop : q.Coprime 65) (out : q ∣ ∑ i ∈ range (n+1), (61:ℕ)^i) :
        ¬n+1 ∣ v.factorization 61+1 := by
      intro len
      have mq := sixty_one_output_mem_of_length hv bal len qn cop out
      exact (cofactor_floor hv bal hs m23 mq away.1 away.2.1).not_gt away.2.2
    have no5 := forbid (n:=4) (q:=131) (by decide) (by decide) (by decide) (by decide +kernel)
    have no53 := forbid (n:=52) (q:=107) (by decide) (by decide) (by decide) (by decide +kernel)
    rcases sixty_one_exponent_four_or_fifty_two_or_ge_one_hundred_six hv bal hs with four | fifty | ok
    · exact (no5 (four ▸ dvd_rfl)).elim
    · exact (no53 (fifty ▸ dvd_rfl)).elim
    · exact ok

end OddPerfect.FiveThirds.TwentyThreeExponent
