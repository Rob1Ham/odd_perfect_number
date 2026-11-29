module

public import OddPerfect.FiveThirdsResidualFloor

/-!
# Arithmetic certificates for residual prime floors

BRANCH_MAP: A1. Each certificate covers every integer greater than one congruent
to one modulo twice its prime length, up to and including its stated cutoff.
-/

public section
namespace OddPerfect.FiveThirds.ResidualFloor

theorem checked_5039 : floorCheck 5039 10079 3335819 (10^9) 17 = true := by decide +kernel

theorem checked_5273 : floorCheck 5273 522955049 728412221 (10^9) 17 = true := by decide +kernel

theorem checked_5309 : floorCheck 5309 169889 38171711 (10^9) 17 = true := by decide +kernel

theorem checked_5441 : floorCheck 5441 10883 3961049 (10^9) 17 = true := by decide +kernel

theorem checked_6173 : floorCheck 6173 12347 8901467 (10^9) 17 = true := by decide +kernel

theorem checked_6287 : floorCheck 6287 88019 504770657 (10^9) 17 = true := by decide +kernel

theorem checked_6299 : floorCheck 6299 768479 1410977 (10^9) 17 = true := by decide +kernel

theorem checked_6473 : floorCheck 6473 673193 28053983 (10^9) 17 = true := by decide +kernel

theorem checked_6827 : floorCheck 6827 289451147 486191633 (10^9) 17 = true := by decide +kernel

theorem checked_8297 : floorCheck 8297 66377 215723 (10^9) 16 = true := by decide +kernel

theorem checked_8663 : floorCheck 8663 17327 121283 (10^9) 16 = true := by decide +kernel

theorem checked_9929 : floorCheck 9929 1092191 10921901 (10^9) 16 = true := by decide +kernel

theorem checked_10799 : floorCheck 10799 21599 27883019 (10^9) 16 = true := by decide +kernel

theorem checked_1583 : floorCheck 1583 3167 31365563 (10^8) 15 = true := by decide +kernel

theorem checked_1601 : floorCheck 1601 12809 493109 (10^8) 15 = true := by decide +kernel

end OddPerfect.FiveThirds.ResidualFloor
