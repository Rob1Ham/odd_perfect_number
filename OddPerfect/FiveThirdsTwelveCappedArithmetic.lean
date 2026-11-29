module

public import OddPerfect.FiveThirdsTwelveCappedCertificates.Base3329Part2

/-!
# Certified coverage of the full three index ranges

BRANCH_MAP: A1. Each page certifies its rejected and surviving rows.
Any prime in the height range therefore yields a disjoint residual or
an outside divisor excluded by the actual cofactor.
-/
public section
namespace OddPerfect.FiveThirds.TwelveCapped
open TwelveDisjoint
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem all_pages_cover : [47,2063,3329].all (fun p =>
    (List.range (cap p / 512 + 1)).all (pageCover p)) = true := by decide +kernel

private theorem all_entries_check : [47,2063,3329].all (fun p =>
    (pages p).all (fun pg => pg.all (checkEntry p))) = true := by
  apply List.all_eq_true.mpr
  intro p base
  have fast : (pages p).all (fun pg => pg.all (fastCheck p)) = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl|rfl|rfl
    · change pages47.all _ = true
      rw [show pages47 = segment47_1 ++ segment47_2 ++ segment47_3 ++ segment47_4 by rfl]
      simp only [List.all_append, segment47_1_checked, segment47_2_checked, segment47_3_checked, segment47_4_checked, Bool.and_self]
    · change pages2063.all _ = true
      rw [show pages2063 = segment2063_1 ++ segment2063_2 ++ segment2063_3 by rfl]
      simp only [List.all_append, segment2063_1_checked, segment2063_2_checked, segment2063_3_checked, Bool.and_self]
    · change pages3329.all _ = true
      rw [show pages3329 = segment3329_1 ++ segment3329_2 by rfl]
      simp only [List.all_append, segment3329_1_checked, segment3329_2_checked, Bool.and_self]
  apply List.all_eq_true.mpr
  intro pg pm
  apply List.all_eq_true.mpr
  intro e em
  exact fast_sound base (List.all_eq_true.mp (List.all_eq_true.mp fast pg pm) e em)

private theorem entry_for_prime {p n : ℕ} (base : p ∈ [47,2063,3329])
    (prime : n.Prime) (bound : n ≤ cap p) : ∃ e ∈ (pages p).flatten, e.1 = n := by
  have kbound : n/512 < cap p / 512 + 1 := by omega
  have checked := List.all_eq_true.mp (List.all_eq_true.mp all_pages_cover p base)
    (n/512) (List.mem_range.mpr kbound)
  have pageeq := beq_iff_eq.mp checked
  have mem : n ∈ pageIndices p (n/512) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨n%512,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩,?_⟩
    · omega
    · simp [bound,prime_candidate prime]
  rw [←pageeq] at mem
  obtain ⟨e,em,en⟩ := List.mem_map.mp mem
  refine ⟨e,List.mem_flatten.mpr ⟨_,?_,em⟩,en⟩
  cases hk : (pages p)[n/512]? with
  | none => simp [hk] at em
  | some pg => simpa [hk] using List.mem_of_getElem? hk

private theorem entry_checked {p : ℕ} {e : Entry} (base : p ∈ [47,2063,3329])
    (mem : e ∈ (pages p).flatten) : checkEntry p e = true := by
  obtain ⟨pg,pm,em⟩ := List.mem_flatten.mp mem
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all_entries_check p base) pg pm) e em

/-- Every prime index within its actual height bound either supplies a
listed residual or forces an outside divisor excluded by the branch. -/
theorem capped_cover {p n : ℕ} (base : p ∈ [47,2063,3329]) (prime : n.Prime) (bound : n ≤ cap p) :
    n ∈ rows p ∨ ∃ d, 1 < d ∧ d.Coprime (65*fixedProduct) ∧ d ∣ geom p n ∧
      (d ≤ 10^6 ∨ (d.Prime ∧ d%3=1)) := by
  obtain ⟨⟨i,d,m⟩,mem,rfl⟩ := entry_for_prime base prime bound
  by_cases hz : d = 0
  · exact Or.inl (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,by simpa using hz⟩,rfl⟩)
  · have h := entry_checked base mem
    simp only [checkEntry,hz,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,
      Bool.or_eq_true] at h
    have hp : 1 < p := by simp at base; omega
    exact Or.inr ⟨d,h.1.1,h.1.2.1,quotient_eq_geom hp ▸ h.1.2.2,h.2⟩

/-- All accepted residuals are positive outside divisors. At 47 and 2063
a nonresidue modulo a prime at most 71 witnesses nonsquareness. -/
theorem capped_good {p n : ℕ} (base : p ∈ [47,2063,3329]) (mem : n ∈ rows p) :
    1 < residual p n ∧ (residual p n).Coprime (65*fixedProduct) ∧
      residual p n ∣ geom p n ∧ (p ≠ 3329 → residual p n%3=1 ∧ ¬IsSquare (residual p n)) := by
  obtain ⟨⟨i,d,m⟩,em,rfl⟩ := List.mem_map.mp mem
  obtain ⟨em,hz⟩ := List.mem_filter.mp em
  have dz : d = 0 := by simpa using hz
  have h := entry_checked base em
  simp only [checkEntry,dz,ite_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
  have hp : 1 < p := by simp at base; omega
  refine ⟨h.1.1,h.1.2.1,quotient_eq_geom hp ▸ h.1.2.2,?_⟩
  intro ne
  obtain ⟨⟨mod3,pos⟩,square⟩ := h.2.resolve_left ne
  refine ⟨mod3,?_⟩
  rintro ⟨x,hx⟩
  have diff := List.all_eq_true.mp square (x%m) (List.mem_range.mpr (Nat.mod_lt _ pos))
  simp [hx,Nat.mul_mod] at diff

end OddPerfect.FiveThirds.TwelveCapped
