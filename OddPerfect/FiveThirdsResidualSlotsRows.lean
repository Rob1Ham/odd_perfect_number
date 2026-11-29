module

public import Mathlib.Data.Nat.Basic

/-!
# Two known prime factors and one anonymous residual prime

BRANCH_MAP: A1. Each row records the length at 61, the two compulsory
named primes and the strict lower bound needed for the remaining divisor.
-/

public section
namespace OddPerfect.FiveThirds.ResidualSlots

structure Row where
  length : ℕ
  a : ℕ
  b : ℕ
  cutoff : ℕ
  deriving DecidableEq, Repr

@[expose] def regularRows : List Row := [
  ⟨431,863,538751,10^9⟩, ⟨521,138587,563723,10^9⟩,
  ⟨1583,3167,31365563,10^8⟩, ⟨1601,12809,493109,10^8⟩,
  ⟨1811,138523391,498698693,10^9⟩, ⟨2819,5639,6348389,10^9⟩,
  ⟨2927,6977969,7785821,10^9⟩, ⟨3761,7523,30089,10^9⟩,
  ⟨5039,10079,3335819,10^9⟩, ⟨5273,522955049,728412221,10^9⟩,
  ⟨5309,169889,38171711,10^9⟩, ⟨5441,10883,3961049,10^9⟩,
  ⟨6173,12347,8901467,10^9⟩, ⟨6287,88019,504770657,10^9⟩,
  ⟨6299,768479,1410977,10^9⟩, ⟨6473,673193,28053983,10^9⟩,
  ⟨6827,289451147,486191633,10^9⟩, ⟨8273,16547,711479,10^8⟩,
  ⟨8297,66377,215723,10^9⟩, ⟨8663,17327,121283,10^9⟩,
  ⟨9929,1092191,10921901,10^9⟩, ⟨10799,21599,27883019,10^9⟩]

end OddPerfect.FiveThirds.ResidualSlots
