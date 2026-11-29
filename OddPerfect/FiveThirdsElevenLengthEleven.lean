module

public import OddPerfect.FiveThirdsElevenPrefix
import OddPerfect.IndexComponent
import Mathlib.Tactic.Primality

/-!
# Residual primes forced when eleven divides the length at 3221

BRANCH_MAP: FIVE_THIRDS_ELEVEN_FOURTHS.
Closure: Exclude the entire 11-divisible length class when at most one prime outside 3221 has exponent at least six.

Brent, Cohen and te Riele's proof-tree row 7303 records the factor chain.
Here the component-length argument applies to arbitrary positive residual
solutions, without a size or support bound.
-/

public section

namespace OddPerfect.FiveThirds

open ArithmeticFunction Finset

private abbrev P : ℕ := 381510691
private abbrev Q : ℕ := 315163118203085670683224621

-- The Lucas witnesses also occur in CountChain35/Primes (primes19)
-- and SizeIndex160/Primes12 (bankLeaf146).
private theorem primeP : P.Prime := by
  change Nat.Prime 381510691
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 19, 71, 857] }])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem primeQ : Q.Prime := by
  change Nat.Prime 315163118203085670683224621
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 5, 11, 10169, 160553, 292479061755151] },
    .lucas { root := 3, primeFactors := [2, 31, 41] },
    .lucas { root := 3, primeFactors := [2, 7, 47, 61] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 257, 953, 2653727] },
    .lucas { root := 5, primeFactors := [2, 97, 13679] },
    .lucas { root := 7, primeFactors := [2, 7, 977] }])

private theorem sigma_component_dvd {t p : ℕ} (ht : 0<t) (hp : p∈t.primeFactors) :
    sigma 1 (p^t.factorization p) ∣ sigma 1 t := by
  rw [(isMultiplicative_sigma (k:=1)).multiplicative_factorization _ ht.ne']
  exact dvd_prod_of_mem _ hp

private theorem residual_prime_mem {t q : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (hq : q.Prime) (hn : ¬q ∣ 3267) (hd : q ∣ sigma 1 t) : q∈t.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hd 3221)).resolve_left hn,ht.ne'⟩

private theorem exclude_short_component {t p e q : ℕ} (ht : 0<t) (h : 3221*sigma 1 t=3267*t)
    (hp : p∈t.primeFactors) (hq : q.Prime ∧ ¬q ∣ 3267 ∧ q<73)
    (hd : q ∣ sigma 1 (p^e)) : t.factorization p ≠ e := by
  intro he
  have hc := sigma_component_dvd ht hp
  rw [he] at hc
  have hm := residual_prime_mem ht h hq.1 hq.2.1 (hd.trans hc)
  exact hq.2.2.not_ge ((eleven_cofactor_shape ht h).2.2.2.2 q hq.1 (Nat.dvd_of_mem_primeFactors hm))

/-- The short component at length eleven forces two named primes. Their exact
exponents are at least six and ten, respectively. -/
theorem eleven_named_primes_of_eleven_dvd_length {t : ℕ} (ht : 0<t)
    (h : 3221*sigma 1 t=3267*t) (hlen : 11 ∣ t.factorization 3221+1) :
    381510691∈t.primeFactors ∧ 315163118203085670683224621∈t.primeFactors ∧
    6≤t.factorization 381510691 ∧ 10≤t.factorization 315163118203085670683224621 := by
  have prime3221 : Nat.Prime 3221 := by norm_num
  obtain ⟨_,sq,_,hd,_⟩ := eleven_cofactor_shape ht h
  have hbase := Nat.mem_primeFactors.mpr ⟨prime3221,hd,ht.ne'⟩
  have hfact : sigma 1 (3221^10)=P*Q := by
    rw [sigma_one_apply_prime_pow prime3221]
    decide +kernel
  have hshort : sigma 1 (3221^10) ∣ sigma 1 (3221^t.factorization 3221) :=
    IndexComponent.sigma_dvd_of_length_dvd (e:=10) prime3221 hlen
  have hpq := hshort.trans (sigma_component_dvd ht hbase)
  rw [hfact] at hpq
  have pm := residual_prime_mem ht h primeP (by decide +kernel) ((dvd_mul_right P Q).trans hpq)
  have qm := residual_prime_mem ht h primeQ (by decide +kernel) ((dvd_mul_left Q P).trans hpq)
  have p2 := exclude_short_component (e:=2) (q:=7) ht h pm (by decide) (by
    rw [sigma_one_apply_prime_pow primeP]; decide +kernel)
  have p4 := exclude_short_component (e:=4) (q:=5) ht h pm (by decide) (by
    rw [sigma_one_apply_prime_pow primeP]; decide +kernel)
  have q2 := exclude_short_component (e:=2) (q:=7) ht h qm (by decide) (by
    rw [sigma_one_apply_prime_pow primeQ]; decide +kernel)
  have q4 := exclude_short_component (e:=4) (q:=5) ht h qm (by decide) (by
    rw [sigma_one_apply_prime_pow primeQ]; decide +kernel)
  have q6 := exclude_short_component (e:=6) (q:=29) ht h qm (by decide) (by
    rw [sigma_one_apply_prime_pow primeQ]; decide +kernel)
  have q8 := exclude_short_component (e:=8) (q:=7) ht h qm (by decide) (by
    rw [sigma_one_apply_prime_pow primeQ]; decide +kernel)
  have pEven := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp sq P primeP)
  have qEven := Nat.even_iff.mp (Nat.isSquare_iff_even_factorization.mp sq Q primeQ)
  have pPos := primeP.factorization_pos_of_dvd ht.ne' (Nat.dvd_of_mem_primeFactors pm)
  have qPos := primeQ.factorization_pos_of_dvd ht.ne' (Nat.dvd_of_mem_primeFactors qm)
  change P∈t.primeFactors ∧ Q∈t.primeFactors ∧ 6≤t.factorization P ∧ 10≤t.factorization Q
  exact ⟨pm,qm,by omega,by omega⟩

/-- A single prime outside 3221 cannot account for all exponents at least six
in the eleven-divisible length class. -/
theorem eleven_single_six_excluded_of_eleven_dvd_length {t : ℕ} (ht : 0<t)
    (hlen : 11 ∣ t.factorization 3221+1)
    (honly : ∃ a, ∀ p∈t.primeFactors, p≠3221 → 6≤t.factorization p → p=a) :
    3221*sigma 1 t≠3267*t := by
  intro h
  obtain ⟨hp,hq,hp6,hq10⟩ := eleven_named_primes_of_eleven_dvd_length ht h hlen
  obtain ⟨a,ha⟩ := honly
  have heq := (ha _ hp (by decide +kernel) hp6).trans (ha _ hq (by decide +kernel)
    ((by decide : 6≤10).trans hq10)).symm
  exact (by decide +kernel : P≠Q) heq

end OddPerfect.FiveThirds
