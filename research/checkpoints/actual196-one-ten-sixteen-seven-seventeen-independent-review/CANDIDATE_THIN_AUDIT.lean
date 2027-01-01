import P196.Actual196NongrowthAdjacency.SixThreeSevenNeutralBitRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.SixThreeSevenNeutralTwoStepHistory
open P196.Actual196NongrowthAdjacency.SixThreeSevenNeutralBitRestriction
set_option autoImplicit false
set_option Elab.async false

example
    (t W r : Nat) (d : Nat → Nat)
    (history : TwoStepNongrowingHistory t W r d) :
    SelectedNeutralHistory t W r d := by
  exact P196.Actual196NongrowthAdjacency.SixThreeSevenNeutralBitRestriction.refine_supplied_neutral_bit t W r d history

example (t W r : Nat) (d : Nat → Nat) :
  P196.Actual196NongrowthAdjacency.SixThreeSevenNeutralBitRestriction.SelectedNeutralHistory t W r d ↔
    (TwoStepNongrowingHistory t W r d ∧ r=0 ∧
  ∃ e K f J, PreviousColumnRow t W d e K 0 ∧ K=W ∧
    wordPrefix (columnSum e K) 5=[3,1,13,14,6] ∧
    wordPrefix (DecimalDigits.carry (columnSum e K)) 6=[0,0,0,1,1,0] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 6=[0,0,1,1,0,0] ∧
    PreviousColumnRow (t-1) K e f J 0 ∧ J=K ∧
    wordPrefix (columnSum f J) 5=[1,10,16,6,13] ∧
    wordPrefix (DecimalDigits.carry (columnSum f J)) 6=[0,0,1,1,0,1] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum f J) (J-i)) 6=[0,1,1,0,1,0]) := by rfl

example (t W r : Nat) (d : Nat → Nat) :
  P196.Actual196NongrowthAdjacency.SixThreeSevenNeutralTwoStepHistory.TwoStepNongrowingHistory t W r d ↔
    (Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[6,3,7,9+5*r,13-r] ∧ 5≤W ∧ r≤1 ∧
  ∃ e K f J, PreviousColumnRow t W d e K 0 ∧ K=W ∧
    wordPrefix (columnSum e K) 5=[3,1,13,14+2*r,6+9*r] ∧
    wordPrefix (DecimalDigits.carry (columnSum e K)) 6=[0,0,0,1,1,r] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 6=[0,0,1,1,r,r] ∧
    PreviousColumnRow (t-1) K e f J 0 ∧ J=K ∧
    wordPrefix (columnSum f J) 5=[1,10,16,6+r,13+4*r] ∧
    wordPrefix (DecimalDigits.carry (columnSum f J)) 6=[0,0,1,1,0,1] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum f J) (J-i)) 6=[0,1,1,0,1,r]) := by rfl

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
  Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode ↔
    (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl

#print axioms P196.Actual196NongrowthAdjacency.SixThreeSevenNeutralBitRestriction.refine_supplied_neutral_bit
