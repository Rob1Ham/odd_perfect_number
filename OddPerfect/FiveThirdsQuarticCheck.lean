module

public import OddPerfect.FiveThirdsQuarticCrossing
public import OddPerfect.FiveThirdsQuarticProducts
import OddPerfect.FiveThirdsQuarticTableProof
import all OddPerfect.FiveThirdsQuarticCrossing

/-!
# Checking every cofactor of the quartic component

BRANCH_MAP: ROOT (five-thirds).
Closure: Passing a finite check for every admissible cofactor and exponent
excludes exponent four at x for the specified support and index bounds.
-/

public section

namespace OddPerfect.FiveThirds

private theorem split_extend {M cap : ℕ} {vs : List ℕ} {r : ℕ × ℕ}
    (hm : M ∈ extendQuarticProducts cap vs r) :
    ∃ n ∈ vs, ∃ j < r.2+1, M=n*r.1^j := by
  obtain ⟨n,hn,hM⟩ := List.mem_flatMap.mp hm
  obtain ⟨hmap,_⟩ := List.mem_filter.mp hM
  obtain ⟨j,hj,hjM⟩ := List.mem_map.mp hmap
  exact ⟨n,hn,j,List.mem_range.mp hj,hjM.symm⟩

private theorem mem_quarticMatches {M u k L Z V : ℕ} (hu : 0<u)
    (hraw : M ∈ quarticProducts u (prefixQuartic Z/(L+1)^k))
    (hcap : M ≤ prefixQuartic Z/(L+1)^k) (hmax : prefixQuartic Z/(L+1)^k ≤ prefixQuartic 25000000000)
    (hpass : prefixQuartic L ≤ M*V^k ∧ M%3=2^k%3) : M ∈ quarticMatches u k L Z V := by
  simp only [quarticProducts,quarticProductRows,List.foldl_cons,List.foldl_nil] at hraw
  obtain ⟨n5,h5,j,hj,rfl⟩ := split_extend hraw
  obtain ⟨n4,h4,e,he,rfl⟩ := split_extend h5
  obtain ⟨n3,h3,d,hd,rfl⟩ := split_extend h4
  obtain ⟨n2,h2,c,hc,rfl⟩ := split_extend h3
  obtain ⟨n1,h1,b,hb,rfl⟩ := split_extend h2
  obtain ⟨n0,h0,a,ha,rfl⟩ := split_extend h1
  obtain rfl : n0=1 := List.mem_singleton.mp h0
  simp only [one_mul] at hcap hpass ⊢
  have hbase := (Nat.le_mul_of_pos_right _ (pow_pos hu j)).trans (hcap.trans hmax)
  have found := fixed_table_contains ha hb hc hd he hbase
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,
    quarticFixedTable.mem_collect found hpass.1 hcap hpass.2⟩

/-- Given the quartic component's cofactor shape, a passing checker yields a contradiction. -/
theorem quarticCheck_sound {u cN cD dN dD L Z V x y : ℕ} {cut : ℕ → ℕ → ℕ → ℕ}
    (test : quarticCheck u cN cD dN dD L Z V cut = true)
    (hu : 5794131 ≤ u) (hup : u.Prime) (hcD : 0<cD) (hdD : 0<dD)
    (hx : 1<x) (hxy : x<y) (hL : L≤x) (hZ : x≤Z) (hcap : Z≤25000000000)
    (hV : y≤V) (hx6 : x%6=5)
    (hlo : (cN:ℚ)/cD * componentAbundancy x 4 * primeAbundancyLimit y ≤ 1)
    (hhi : 1 ≤ (dN:ℚ)/dD * componentAbundancy x 4 * primeAbundancyLimit y)
    (shape : ∃ M k : ℕ, 0<M ∧ k≤3 ∧ prefixQuartic x=M*y^k ∧ M.factorization 61≤3 ∧
      (∀ q ∈ M.primeFactors, q ∈ ({61,131,251,5231,21491,u} : Finset ℕ) ∧ q%5=1) ∧
      (0<k → y%30=11) ∧ M%3=2^k%3) : False := by
  obtain ⟨M,k,hM,hk,he,h61,hs,hm30,hm3⟩ := shape
  let cap := prefixQuartic Z / (L+1)^k
  have htop : cap ≤ prefixQuartic 25000000000 :=
    (Nat.div_le_self _ _).trans (quartic_mono hcap)
  have hMcap : M ≤ cap := (Nat.le_div_iff_mul_le (pow_pos (Nat.succ_pos L) _)).mpr (calc
    M*(L+1)^k ≤ M*y^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := he.symm
    _ ≤ _ := quartic_mono hZ)
  have hpass : prefixQuartic L ≤ M*V^k ∧ M%3=2^k%3 :=
    ⟨(quartic_mono hL).trans (he.le.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hV k))),hm3⟩
  have hc := List.all_eq_true.mp test k (List.mem_range.mpr (by omega))
  have hmem : M ∈ quarticMatches u k L Z V :=
    mem_quarticMatches hup.pos (mem_quarticProducts hu hup hM hMcap htop h61 hs) hMcap htop hpass
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hmem
  have hmi : (M,i) ∈ (quarticMatches u k L Z V).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hi
  have hMk := List.all_eq_true.mp hc (M,i) hmi
  exact quarticCrossing_sound hMk hcD hdD hx (by omega)
    hL hZ hV hx6 (fun hn => hm30 (Nat.pos_of_ne_zero hn)) hlo hhi he

end OddPerfect.FiveThirds
