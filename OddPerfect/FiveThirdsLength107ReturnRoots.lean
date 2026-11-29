module

public import OddPerfect.FiveThirdsLength107
import all OddPerfect.FiveThirdsReturnRoots
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Primality.Lucas

/-!
# Small integer representatives of cubic return roots at the length-107 prime

BRANCH_MAP: A1. Closure: when the remaining supplier must return three copies
of the prime at length 107, each of its three possible orders forces the base
above the size compatible with Nielsen's bound.
-/

public section
namespace OddPerfect.FiveThirds
open Mathlib.Tactic.Primality

private abbrev cubeModulus := length107Output^3

set_option exponentiation.threshold 560 in
/-- A complete run through the nonidentity powers of a unit gives a lower
bound for any integer greater than one killed by its order modulo the cube. -/
private theorem cubic_root_large_of_scan {p d g : ℕ} (hp : 1 < p) (hd : 0 < d)
    (period : powMod g d cubeModulus = 1)
    (tested : scan cubeModulus g (10^560) (d-1) (g % cubeModulus) = true)
    (root : cubeModulus ∣ p^d-1) : 10^560 < p := by
  let m := cubeModulus
  have hm : 10^560 < m := by decide +kernel
  let : NeZero m := ⟨by omega⟩
  let : IsCyclic (ZMod m)ˣ := ZMod.isCyclic_units_of_prime_pow length107Output
    length_one_hundred_seven_output_prime (by decide) 3
  have hpow : (p : ZMod m)^d = 1 := by
    have hdvd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < p))).mpr root
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ m).mpr hdvd.symm
  have gpow : (g : ZMod m)^d = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod _ m, ← powMod_def]
    exact congrArg (fun n : ℕ => (n : ZMod m)) period
  let v := (IsUnit.of_pow_eq_one gpow hd.ne').unit
  let u := (IsUnit.of_pow_eq_one hpow hd.ne').unit
  have hv : (v : ZMod m) = g := IsUnit.unit_spec _
  have hu : (u : ZMod m) = p := IsUnit.unit_spec _
  have hvpow : v^d = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val, hv, Units.val_one] using gpow)
  have hupow : u^d = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val, hu, Units.val_one] using hpow)
  have hev (i : ℕ) : ((v^i : (ZMod m)ˣ) : ZMod m).val = g^i % m := by
    rw [Units.val_pow_eq_pow_val, hv, ← Nat.cast_pow, ZMod.val_natCast]
  have hone : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
  have gap {i : ℕ} (hi : 0 < i) (hlt : i < d) : 10^560 < g^i % m := by
    have hstart : scan m g (10^560) (d-1) (g^1 % m) = true := by simpa using tested
    have h := scan_sound (i := 1) (j := i-1) hstart (by omega)
    rwa [show 1+(i-1) = i by omega] at h
  have full : orderOf v = d := by
    have hle := orderOf_le_of_pow_eq_one hd hvpow
    by_contra! hn
    have outside := gap (orderOf_pos v) (by omega)
    rw [← hev, pow_orderOf_eq_one, Units.val_one, hone] at outside
    omega
  obtain ⟨i, hi, heq⟩ := power_cover hupow full
  by_contra! small
  have same : g^i % m = p := by
    rw [← hev, heq, hu, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt small hm)]
  cases i with
  | zero => simp only [pow_zero, Nat.mod_eq_of_lt (by omega : 1 < m)] at same; omega
  | succ i => exact (Nat.not_lt_of_ge small) (same ▸ gap (Nat.succ_pos _) hi)

private abbrev generator31 : ℕ :=
  4415483443585587326326704624747951139576789456640091048195484964911494255516255725455794202800471006710618750209421390335243777798442386390357534779097202972560834895984596919468523073445281398278984459630739224710516006455855826258516288875135383877508539443515652099125358615219442472530284340108784720244193282052079656973315965667734019152689931953679433272547212038103325832898319032840579754073480238351926240087237480234584777246264969663853931230012523409832011167837005106447892594263563041856246891005894713690564637721578276663020126142703532479969803691904

private abbrev generator61 : ℕ :=
  4723290190844518729499748883077888514106310024679793991173710394290266111991502829297010445537725468291779341887538800577687358386127616499243108755973257168834570942472722256433198861083777297587696971700210755145688448539342744060259708839061465035985896840383210665730414161174064337356912011292475637068356757169653650597126227958476813737821133328621498936218035833670513338582636832382148934103213692014470659434520333728234650978583503961960672640592392416306712579461948797297889277617908062921257216043558637327936073698840174514843088420848638790250062640626

private abbrev generator107 : ℕ :=
  5402127191433207286146844983162115235651660051128490667880952052442029936145534967523817748781864904047974132465442034483928203047860388535752222048534521967003901344467133196267571311120143114053048712284241669383784951027937515851842647036540561751245665189752561655723625343802508249702828249165249204766009773800559657787508351242487184597751693230456164870465736946943851075583702103332987811063795149037533896017950069316223334418394949069016560062586439276762599125056305345028608929537211686649594053578336666133220736581371759235798997529222095306754773149220

/-- Every nontrivial positive base whose indicated power is one modulo the
cube of the length-107 prime exceeds ten to the power 560. -/
theorem length107_cubic_return_root_large {p d : ℕ} (hp : 1 < p)
    (indices : d = 31 ∨ d = 61 ∨ d = 107) (root : length107Output^3 ∣ p^d-1) :
    10^560 < p := by
  rcases indices with rfl | rfl | rfl
  · exact cubic_root_large_of_scan (g := generator31) hp (by decide)
      (by decide +kernel) (by decide +kernel) root
  · exact cubic_root_large_of_scan (g := generator61) hp (by decide)
      (by decide +kernel) (by decide +kernel) root
  · exact cubic_root_large_of_scan (g := generator107) hp (by decide)
      (by decide +kernel) (by decide +kernel) root

end OddPerfect.FiveThirds
