import P196.CapActualFirstHitAlternatingInteriorObstruction

open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization DecimalMass
open Actual196OneGrowthFirstHitNine
open Actual196SixThirteenFirstFamilyZeroSixth
open CapActualFirstHitInteriorBlockBudget
open CapActualFirstHitAlternatingInteriorObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualFirstHitAlternatingInteriorObstruction.original_final_alternating_block
example (tau W F : Nat) (g final : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final) :
    FirstHitSegment tau W F g final ∧
    ∀ a n, a+2*n<W →
      wordSum (fun j => columnSum final F (a+2*j+1)) n +
          carryReduced (columnSum g W) (a+2*n) =
        wordSum (fun j => columnSum final F (a+2*j+2)) n +
          carryReduced (columnSum g W) a ∧
      wordSum (fun j => columnSum final F (a+2*j+1)) n ≤
        wordSum (fun j => columnSum final F (a+2*j+2)) n+9 ∧
      wordSum (fun j => columnSum final F (a+2*j+2)) n ≤
        wordSum (fun j => columnSum final F (a+2*j+1)) n+9 :=
  original_final_alternating_block tau W F g final segment0

#print CapActualFirstHitAlternatingInteriorObstruction.original_final_alternating_block
#print axioms CapActualFirstHitAlternatingInteriorObstruction.original_final_alternating_block

#check @CapActualFirstHitAlternatingInteriorObstruction.original_zero_sixth_alternating_length
example (tau W F t L T : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : ZeroSixthGrowingHistory t L T d) (time0 : t+35=tau) :
    ZeroSixthGrowingHistory t L T d ∧
    FirstHitSegment tau W F g final ∧
    (iterPairs (columnSum d L) L 34).1=W ∧
    ∀ a n, a+2*n<W →
      ((∀ j, j<n →
        (iterPairs (columnSum d L) L 35).2 (a+2*j+2) <
          (iterPairs (columnSum d L) L 35).2 (a+2*j+1)) ∨
       (∀ j, j<n →
        (iterPairs (columnSum d L) L 35).2 (a+2*j+1) <
          (iterPairs (columnSum d L) L 35).2 (a+2*j+2))) →
      n≤9 :=
  original_zero_sixth_alternating_length
    tau W F t L T g final d segment0 old time0

#print CapActualFirstHitAlternatingInteriorObstruction.original_zero_sixth_alternating_length
#print axioms CapActualFirstHitAlternatingInteriorObstruction.original_zero_sixth_alternating_length

#check @CapActualFirstHitAlternatingInteriorObstruction.original_final_alternating_block
#check @CapActualFirstHitAlternatingInteriorObstruction.original_zero_sixth_alternating_length
