module

public import OddPerfect.FiveThirdsResidualFloorBatches

/-!
# Batched arithmetic certificate for a residual prime floor

BRANCH_MAP: A1. Each leaf certifies a disjoint block of consecutive progression
terms. Multiplicativity of coprimality combines the leaves without repeating
the large numerical checks.
-/

public section
namespace OddPerfect.FiveThirds.ResidualFloor

set_option Elab.async false

private theorem block0_1811 : (residual 1811 138523391 498698693).Coprime
    (blockProduct 3622 3623 15) := by decide +kernel

private theorem block1_1811 : (residual 1811 138523391 498698693).Coprime
    (blockProduct 3622 118689319 15) := by decide +kernel

private theorem block2_1811 : (residual 1811 138523391 498698693).Coprime
    (blockProduct 3622 237375015 15) := by decide +kernel

private theorem block3_1811 : (residual 1811 138523391 498698693).Coprime
    (blockProduct 3622 356060711 15) := by decide +kernel

private theorem block4_1811 : (residual 1811 138523391 498698693).Coprime
    (blockProduct 3622 474746407 15) := by decide +kernel

private theorem block5_1811 : (residual 1811 138523391 498698693).Coprime
    (blockProduct 3622 593432103 15) := by decide +kernel

private theorem block6_1811 : (residual 1811 138523391 498698693).Coprime
    (blockProduct 3622 712117799 15) := by decide +kernel

private theorem block7_1811 : (residual 1811 138523391 498698693).Coprime
    (blockProduct 3622 830803495 15) := by decide +kernel

private theorem block8_1811 : (residual 1811 138523391 498698693).Coprime
    (initialTerms 3622 949489191 15 13946) := by decide +kernel

private theorem allBlocks_1811 : (residual 1811 138523391 498698693).Coprime
    (initialTerms 3622 3623 19 276090) :=
  (initial_join (t := 18) (by decide)
    (block_join (t := 17)
      (block_join (t := 16)
        (block_join (t := 15) block0_1811 block1_1811)
        (block_join (t := 15) block2_1811 block3_1811))
      (block_join (t := 16)
        (block_join (t := 15) block4_1811 block5_1811)
        (block_join (t := 15) block6_1811 block7_1811)))
    (initial_short (t := 17) (by decide)
      (initial_short (t := 16) (by decide)
        (initial_short (t := 15) (by decide)
          block8_1811))))

theorem checked_1811 : floorCheck 1811 138523391 498698693 (10^9) 19 = true :=
  floorCheck_of_blocks (by decide) (by decide) (by decide) (by decide) allBlocks_1811

private theorem block0_2819 : (residual 2819 5639 6348389).Coprime
    (blockProduct 5638 5639 15) := by decide +kernel

private theorem block1_2819 : (residual 2819 5639 6348389).Coprime
    (blockProduct 5638 184751623 15) := by decide +kernel

private theorem block2_2819 : (residual 2819 5639 6348389).Coprime
    (blockProduct 5638 369497607 15) := by decide +kernel

private theorem block3_2819 : (residual 2819 5639 6348389).Coprime
    (blockProduct 5638 554243591 15) := by decide +kernel

private theorem block4_2819 : (residual 2819 5639 6348389).Coprime
    (blockProduct 5638 738989575 15) := by decide +kernel

private theorem block5_2819 : (residual 2819 5639 6348389).Coprime
    (initialTerms 5638 923735559 15 13527) := by decide +kernel

private theorem allBlocks_2819 : (residual 2819 5639 6348389).Coprime
    (initialTerms 5638 5639 18 177367) :=
  (initial_join (t := 17) (by decide)
    (block_join (t := 16)
      (block_join (t := 15) block0_2819 block1_2819)
      (block_join (t := 15) block2_2819 block3_2819))
    (initial_short (t := 16) (by decide)
      (initial_join (t := 15) (by decide) block4_2819 block5_2819)))

theorem checked_2819 : floorCheck 2819 5639 6348389 (10^9) 18 = true :=
  floorCheck_of_blocks (by decide) (by decide) (by decide) (by decide) allBlocks_2819

private theorem block0_2927 : (residual 2927 6977969 7785821).Coprime
    (blockProduct 5854 5855 15) := by decide +kernel

private theorem block1_2927 : (residual 2927 6977969 7785821).Coprime
    (blockProduct 5854 191829727 15) := by decide +kernel

private theorem block2_2927 : (residual 2927 6977969 7785821).Coprime
    (blockProduct 5854 383653599 15) := by decide +kernel

private theorem block3_2927 : (residual 2927 6977969 7785821).Coprime
    (blockProduct 5854 575477471 15) := by decide +kernel

private theorem block4_2927 : (residual 2927 6977969 7785821).Coprime
    (blockProduct 5854 767301343 15) := by decide +kernel

private theorem block5_2927 : (residual 2927 6977969 7785821).Coprime
    (initialTerms 5854 959125215 15 6983) := by decide +kernel

private theorem allBlocks_2927 : (residual 2927 6977969 7785821).Coprime
    (initialTerms 5854 5855 18 170823) :=
  (initial_join (t := 17) (by decide)
    (block_join (t := 16)
      (block_join (t := 15) block0_2927 block1_2927)
      (block_join (t := 15) block2_2927 block3_2927))
    (initial_short (t := 16) (by decide)
      (initial_join (t := 15) (by decide) block4_2927 block5_2927)))

theorem checked_2927 : floorCheck 2927 6977969 7785821 (10^9) 18 = true :=
  floorCheck_of_blocks (by decide) (by decide) (by decide) (by decide) allBlocks_2927

private theorem block0_3761 : (residual 3761 7523 30089).Coprime
    (blockProduct 7522 7523 15) := by decide +kernel

private theorem block1_3761 : (residual 3761 7523 30089).Coprime
    (blockProduct 7522 246488419 15) := by decide +kernel

private theorem block2_3761 : (residual 3761 7523 30089).Coprime
    (blockProduct 7522 492969315 15) := by decide +kernel

private theorem block3_3761 : (residual 3761 7523 30089).Coprime
    (blockProduct 7522 739450211 15) := by decide +kernel

private theorem block4_3761 : (residual 3761 7523 30089).Coprime
    (initialTerms 7522 985931107 15 1871) := by decide +kernel

private theorem allBlocks_3761 : (residual 3761 7523 30089).Coprime
    (initialTerms 7522 7523 18 132943) :=
  (initial_join (t := 17) (by decide)
    (block_join (t := 16)
      (block_join (t := 15) block0_3761 block1_3761)
      (block_join (t := 15) block2_3761 block3_3761))
    (initial_short (t := 16) (by decide)
      (initial_short (t := 15) (by decide)
        block4_3761)))

theorem checked_3761 : floorCheck 3761 7523 30089 (10^9) 18 = true :=
  floorCheck_of_blocks (by decide) (by decide) (by decide) (by decide) allBlocks_3761

end OddPerfect.FiveThirds.ResidualFloor
