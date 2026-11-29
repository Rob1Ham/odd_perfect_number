module

public import OddPerfect.FiveThirdsTwelveCappedRows
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic

/-!
# Arithmetic certificates for all prime indices at the three fixed bases

BRANCH_MAP: A1. A rejected index has an outside divisor below the proven
prime floor or a prime divisor one modulo three. For the surviving indices
at 47 and 2063 a small quadratic nonresidue certifies that their residuals
are nonsquares. These two sources then require two distinct primes each.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
open TwelveDisjoint

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000

@[expose] def quotient (p n : ℕ) : ℕ := (p^n-1)/(p-1)

theorem quotient_eq_geom {p n : ℕ} (hp : 1 < p) : quotient p n = geom p n := by
  unfold quotient geom
  rw [← geom_sum_mul_of_one_le hp.le, Nat.mul_div_cancel _ (by omega : 0 < p-1)]

@[expose] def trialProduct : ℕ := 68514381077363375931297585133106871211263298280533036933892918251948709516798243984304128734094417522976396644365371353517785270323373257977640029350380903895427571177891906446331289795819093455185030994882772103070488137552785487937736505567155518212479976352319939401778202578492759254382623135959961447778222080000000000000000000000000000000000000000000000

private theorem trial_eq : trialProduct = Nat.factorial 193 := by decide +kernel

@[expose] def candidate (n : ℕ) : Bool :=
  if n ≤ 193 then decide n.Prime else decide (n.Coprime trialProduct)

theorem prime_candidate {n : ℕ} (hp : n.Prime) : candidate n = true := by
  unfold candidate
  split <;> apply decide_eq_true
  · exact hp
  · rw [trial_eq]
    exact hp.coprime_factorial_of_lt (by omega)

@[expose] def pageIndices (p k : ℕ) : List ℕ :=
  ((List.range 512).map (fun j => 512*k+j)).filter (fun n => n ≤ cap p && candidate n)

@[expose] def pageCover (p k : ℕ) : Bool :=
  ((pages p)[k]?.getD []).map Prod.fst == pageIndices p k

@[expose] def checkEntry (p : ℕ) (e : Entry) : Bool :=
  let (n,d,m) := e
  let g := quotient p n
  if d = 0 then
    let r := residual p n
    decide (1 < r ∧ r.Coprime (65*fixedProduct) ∧ r ∣ g) &&
      (p == 3329 || (decide (r%3=1 ∧ 0<m) &&
        (List.range m).all (fun j => j*j % m != r%m)))
  else
    decide (1 < d ∧ d.Coprime (65*fixedProduct) ∧ d ∣ g) &&
      (decide (d ≤ 10^6) || decide (d.Prime ∧ d%3=1))

/-- Four radix-16 steps handle every index in the height ranges. The last
step evaluates any remaining quotient exactly, so correctness holds for every index. -/
@[expose] def nibblePower : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, n, m => b^n %m
  | k+1, b, n, m => ((nibblePower k b (n/16) m)^16 * b^(n%16))%m
private theorem nibblePower_eq (k b n m : ℕ) : nibblePower k b n m = b^n%m := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp [nibblePower, ih, ← ZMod.natCast_eq_natCast_iff', ← pow_mul, ← pow_add, Nat.div_add_mod']

/-- Compute a geometric quotient modulo a small number by powering only
modulo the product of the denominator and that number. -/
@[expose] def residueAt (p n d m : ℕ) : ℕ :=
  ((nibblePower 4 p n (d*m) + (d*m-1)) % (d*m))/d

private theorem residueAt_eq {p n d m : ℕ} (hp : 0<p) (hd : 0<d) (hm : 0<m) :
    residueAt p n d m = ((p^n-1)/d)%m := by
  unfold residueAt
  rw [←Nat.mod_mul_right_div_self]
  have hpow : 0 < p^n := Nat.pow_pos hp
  have hdm : 0 < d*m := Nat.mul_pos hd hm
  rw [nibblePower_eq, Nat.mod_add_mod]
  have hh : p^n + (d*m-1) = p^n-1 + d*m := by omega
  rw [hh,Nat.add_mod_right]

private theorem big_residual {p n : ℕ} (base : p ∈ [47,2063,3329]) (hn : 3≤n) :
    1<residual p n := by
  have hp : 1<p := by simp at base; omega
  have den : 0 < (p-1)*strip p n := by
    apply Nat.mul_pos (by omega : 0 < p-1)
    unfold strip
    split_ifs <;> decide
  have pp := Nat.pow_le_pow_right (by omega : 0<p) hn
  have bb : 2*((p-1)*strip p n) ≤ p^3-1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl|rfl|rfl <;> unfold strip <;> split_ifs <;> first | decide | omega
  exact (Nat.le_div_iff_mul_le den).mpr (bb.trans (by omega))

/-- Reflection for each table row uses modular arithmetic throughout. -/
@[expose] def fastCheck (p : ℕ) (e : Entry) : Bool :=
  let (n,d,m) := e
  let c := 65*fixedProduct
  let k := (p-1)*strip p n
  if d = 0 then
    decide (3≤n ∧ (residueAt p n k c).Coprime c ∧ residueAt p n (p-1) (strip p n) = 0) &&
      (p == 3329 || (decide (residueAt p n k 3=1 ∧ 0<m) &&
        (List.range m).all (fun j => j*j % m != residueAt p n k m)))
  else
    decide (1<d ∧ d.Coprime c ∧ residueAt p n (p-1) d = 0) &&
      (decide (d≤10^6) || decide (d.Prime ∧ d%3=1))

theorem fast_sound {p : ℕ} {e : Entry} (base : p ∈ [47,2063,3329])
    (pass : fastCheck p e = true) : checkEntry p e = true := by
  rcases e with ⟨n,d,m⟩
  have hp : 1<p := by simp at base; omega
  have hd : 0 < p-1 := by omega
  have hs : 0 < strip p n := by unfold strip; split_ifs <;> decide
  have hk := Nat.mul_pos hd hs
  have hc : 0 < 65*fixedProduct := by decide
  by_cases hz : d=0
  · simp only [fastCheck,hz,ite_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at pass
    simp only [checkEntry,hz,ite_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq]
    obtain ⟨⟨hn,copr,div⟩,strong⟩ := pass
    rw [residueAt_eq (by omega : 0<p) hk hc] at copr
    change ((residual p n) % (65*fixedProduct)).Coprime (65*fixedProduct) at copr
    have actual : (residual p n).Coprime (65*fixedProduct) := by
      change (residual p n).gcd (65*fixedProduct) = 1
      rw [Nat.gcd_comm,Nat.gcd_rec]
      exact copr
    rw [residueAt_eq (by omega : 0<p) hd hs] at div
    have hdiv : strip p n ∣ quotient p n := Nat.dvd_of_mod_eq_zero div
    have rdiv : residual p n ∣ quotient p n := by
      exact (Nat.div_div_eq_div_mul _ _ _ ▸ Nat.div_dvd_of_dvd hdiv :
        (p^n-1)/((p-1)*strip p n) ∣ quotient p n)
    refine ⟨⟨big_residual base hn,actual,rdiv⟩,?_⟩
    rcases strong with h|⟨⟨h,hm⟩,ns⟩
    · exact Or.inl h
    · rw [residueAt_eq (by omega : 0<p) hk (by decide : 0 < 3)] at h
      rw [residueAt_eq (by omega : 0<p) hk hm] at ns
      exact Or.inr ⟨⟨h,hm⟩,ns⟩
  · simp only [fastCheck,hz,ite_false,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at pass
    simp only [checkEntry,hz,ite_false,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
    obtain ⟨⟨big,cop,div⟩,other⟩ := pass
    rw [residueAt_eq (by omega : 0<p) hd (by omega : 0<d)] at div
    exact ⟨⟨big,cop,Nat.dvd_of_mod_eq_zero div⟩,other⟩

end OddPerfect.FiveThirds.TwelveCapped
