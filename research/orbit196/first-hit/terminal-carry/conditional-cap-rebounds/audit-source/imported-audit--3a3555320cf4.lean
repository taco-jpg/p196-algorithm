import P196.CapActualFirstHitInteriorBlockBudget

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization DecimalMass
open Actual196OneGrowthFirstHitNine
open Actual196SixThirteenFirstFamilyZeroSixth
open CapActualFirstHitFirstFamilyZeroSixthLink
open CapActualFirstHitInteriorBlockBudget

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualFirstHitInteriorBlockBudget.growing_low_interior_block_budget
example (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hlow : GrowingLow q L) : InteriorBlockBudget q L :=
  growing_low_interior_block_budget q L ha hlow

#check @CapActualFirstHitInteriorBlockBudget.original_zero_sixth_interior_block_budget
example (tau W F t L T : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : ZeroSixthGrowingHistory t L T d) (time0 : t+35=tau) :
    ZeroSixthGrowingHistory t L T d ∧
    FirstHitSegment tau W F g final ∧
    Canonical (orbit (value d L) 34) g W ∧
    (iterPairs (columnSum d L) L 34).1=W ∧
    (∀ i, i<W →
      (iterPairs (columnSum d L) L 34).2 i=columnSum g W i) ∧
    InteriorBlockBudget (iterPairs (columnSum d L) L 34).2
      (iterPairs (columnSum d L) L 34).1 :=
  original_zero_sixth_interior_block_budget
    tau W F t L T g final d segment0 old time0

#check @CapActualFirstHitInteriorBlockBudget.first_hit_same_family_interior_block_budget
example (tau W F : Nat) (g final : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final) :
    ∃ p K,
      FirstHitSameFirstFamilyLink tau W F K g final p ∧
      InteriorBlockBudget (columnSum g W) W ∧
      (∀ (t L T : Nat) (d : Nat → Nat),
        ZeroSixthGrowingHistory t L T d → t+35=tau →
        (iterPairs (columnSum d L) L 34).1=W ∧
        (∀ i, i<W →
          (iterPairs (columnSum d L) L 34).2 i=columnSum g W i) ∧
        InteriorBlockBudget (iterPairs (columnSum d L) L 34).2
          (iterPairs (columnSum d L) L 34).1) :=
  first_hit_same_family_interior_block_budget tau W F g final segment0

#print CapActualFirstHitInteriorBlockBudget.growing_low_interior_block_budget
#print axioms CapActualFirstHitInteriorBlockBudget.growing_low_interior_block_budget
#print CapActualFirstHitInteriorBlockBudget.original_zero_sixth_interior_block_budget
#print axioms CapActualFirstHitInteriorBlockBudget.original_zero_sixth_interior_block_budget
#print CapActualFirstHitInteriorBlockBudget.first_hit_same_family_interior_block_budget
#print axioms CapActualFirstHitInteriorBlockBudget.first_hit_same_family_interior_block_budget

#check @CapActualFirstHitInteriorBlockBudget.growing_low_interior_block_budget
#check @CapActualFirstHitInteriorBlockBudget.original_zero_sixth_interior_block_budget
#check @CapActualFirstHitInteriorBlockBudget.first_hit_same_family_interior_block_budget
