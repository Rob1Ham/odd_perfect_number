module

public import OddPerfect.FiveThirdsThirteenSquareTail
public import OddPerfect.PerfectSquareRestrictedTail
import all OddPerfect.PerfectSquareTailBound
import OddPerfect.SizeBound300

/-!
# Direct square completion in the 3², 5, 13² branch

BRANCH_MAP: ROOT, five-thirds with exact exponents two at 3 and 13 and
one at 5. Moving 13² to the canonical fixed part determines the remaining
square tail by a gcd. The common divisors 5 and 61 sharpen the lower bound
on the original canonical fixed part.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction SquareTail

/-- The original square part with its 13² removed is the direct gcd candidate.
The executable test returns this precise tail. -/
theorem thirteen_direct_square_completion {N : ℕ} (hN : N.Perfect) (h5 : N.factorization 5=1)
    (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    let T := 169*fixedPart N
    let U := squarePart N/169
    U=sigma 1 T/(Nat.gcd (2*T) (sigma 1 T)) ∧
      sigma 1 U=T/(Nat.gcd T (sigma 1 T)) ∧ restrictedSquareCompletion T=some U := by
  obtain ⟨hT,hU,hc,prod,_,hs⟩ := thirteen_square_tail_split hN h5 h3 h13
  have hp := prod.symm ▸ hN
  exact ⟨(restricted_tail_gcd_identities hT hU hc hp hs).1,
    (restricted_tail_gcd_identities hT hU hc hp hs).2,
    (restrictedSquareCompletion_eq_some_iff hT).mpr ⟨hU,hc,hs,hp⟩⟩

/-- Both 5 and 61 divide the common factor canceled from T and σ(T). -/
theorem thirteen_gcd_multiple {N : ℕ} (hN : N.Perfect) (h5 : N.factorization 5=1)
    (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    let T := 169*fixedPart N
    305∣Nat.gcd T (sigma 1 T) := by
  let T := 169*fixedPart N
  let U := squarePart N/169
  obtain ⟨hT,hU,hc,prod,_,hs⟩ := thirteen_square_tail_split hN h5 h3 h13
  have bal : sigma 1 T*sigma 1 U=(2*T)*U := perfect_balance hT hU hc (prod.symm ▸ hN)
  have p5 : Nat.Prime 5 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p61 : Nat.Prime 61 := by decide
  have hf : 0<fixedPart N := fixedPart_pos N
  have hfm : 5 ∈ (fixedPart N).primeFactors := Finsupp.mem_support_iff.mpr (by
    change (fixedPart N).factorization 5≠0
    simp [fixedPart_valuation,h5])
  have h5T : 5∣T := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hfm) 169
  have h5σU := inert_not_dvd_tail_sigma hU (fun p hm => (hs p hm).1) p5 (by decide)
  have h5σT : 5∣sigma 1 T := by
    apply Or.resolve_right (p5.dvd_mul.mp _) h5σU
    rw [bal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5T 2) U
  have h13not : ¬13∣fixedPart N := by
    intro hd
    have hm := Nat.mem_primeFactors.mpr ⟨p13,hd,hf.ne'⟩
    have hv : (fixedPart N).factorization 13≠0 := Finsupp.mem_support_iff.mp hm
    simp [fixedPart_valuation,h13] at hv
  have hco : Nat.Coprime 169 (fixedPart N) := (p13.coprime_iff_not_dvd.mpr h13not).pow_left 2
  have h61σT : 61∣sigma 1 T := by
    rw [show T=169*fixedPart N from rfl,isMultiplicative_sigma.map_mul_of_coprime hco]
    apply dvd_mul_of_dvd_left
    rw [show (169:ℕ)=13^2 from rfl,sigma_one_apply_prime_pow p13]
    decide
  have hn61U : ¬61∣U := by
    intro hd
    exact (hs 61 (Nat.mem_primeFactors.mpr ⟨p61,hd,hU.ne'⟩)).2 (by decide)
  have h61T : 61∣T := by
    have hd := dvd_mul_of_dvd_left h61σT (sigma 1 U)
    rw [bal] at hd
    exact (p61.dvd_mul.mp ((p61.dvd_mul.mp hd).resolve_right hn61U)).resolve_left (by decide)
  exact (by decide : Nat.Coprime 5 61).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_gcd h5T h5σT) (Nat.dvd_gcd h61T h61σT)

/-- The relocated specified part exceeds ten to the 150th for an odd product. -/
theorem thirteen_relocated_fixedPart_gt_ten_pow_150 {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    10^150<169*fixedPart N := by
  obtain ⟨_,hU,hc,prod,_,hs⟩ := thirteen_square_tail_split hN h5 h3 h13
  have hF := fixedPart_pos N
  exact restricted_specified_gt_ten_pow_150 (by omega) hU hc (prod.symm ▸ ho) (prod.symm ▸ hN) hs

set_option exponentiation.threshold 400 in
/-- The original canonical fixed part exceeds ten to the 149th. -/
theorem thirteen_fixedPart_gt_ten_pow_149 {N : ℕ} (ho : Odd N) (hN : N.Perfect)
    (h5 : N.factorization 5=1) (h3 : N.factorization 3=2) (h13 : N.factorization 13=2) :
    10^149<fixedPart N := by
  let T := 169*fixedPart N
  let U := squarePart N/169
  let g := Nat.gcd T (sigma 1 T)
  obtain ⟨hT,hU,_,prod,hv3,_⟩ := thirteen_square_tail_split hN h5 h3 h13
  change T*U=N at prod
  have hg : 305≤g := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hT)
    (thirteen_gcd_multiple hN h5 h3 h13)
  have hUne : U≠1 := by
    intro he
    change U.factorization 3=2 at hv3
    simp [he] at hv3
  have hle : U≤sigma 1 U := (self_lt_sigma_of_one_lt (by omega : 1<U)).le
  have hgt : g* sigma 1 U=T := by
    rw [(thirteen_direct_square_completion hN h5 h3 h13).2.1]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left T (sigma 1 T))
  have hsmall : 305*U≤T := (Nat.mul_le_mul hg hle).trans_eq hgt
  have hbig := ten_pow_three_hundred_lt_of_odd_perfect ho hN
  by_contra! hf
  have upper : 305*N<305*10^300 := calc
    305*N = T*(305*U) := by rw [←prod]; ac_rfl
    _ ≤ T*T := Nat.mul_le_mul_left T hsmall
    _ = 169^2*(fixedPart N*fixedPart N) := by dsimp [T]; ring
    _ ≤ 169^2*(10^149*10^149) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hf hf)
    _ < 305*10^300 := by decide
  exact upper.not_ge (Nat.mul_le_mul_left 305 hbig.le)

end OddPerfect.FiveThirds
