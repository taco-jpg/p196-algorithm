import P196.Actual196NongrowthAdjacency.VoneNextModeClassification
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction
open P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory
open P196.Actual196NongrowthAdjacency.VoneNextModeClassification
set_option autoImplicit false
set_option Elab.async false
example
    (t L a b c w u z mode : Nat) (d e : Nat → Nat) (K : Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (order : u≤w)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z])
    (previous : PreviousColumnRow t L d e K mode) :
    CompleteModeHistory t L a b c w u z mode d e K := by
  exact P196.Actual196NongrowthAdjacency.VoneNextModeClassification.classify_supplied_vone_next_mode t L a b c w u z mode d e K aBit bBit cBit wBit uBit zBit order room can word previous
#print axioms P196.Actual196NongrowthAdjacency.VoneNextModeClassification.classify_supplied_vone_next_mode
example
    (t L a b c w u z : Nat) (d : Nat → Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (order : u≤w)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z]) :
    ∃ e K mode, CompleteModeHistory t L a b c w u z mode d e K := by
  exact P196.Actual196NongrowthAdjacency.VoneNextModeClassification.actual_vone_next_mode_classification t L a b c w u z d aBit bBit cBit wBit uBit zBit order room can word
#print axioms P196.Actual196NongrowthAdjacency.VoneNextModeClassification.actual_vone_next_mode_classification
example
    (t L a b c w u z mode : Nat) (d e : Nat → Nat) (K : Nat) :
    P196.Actual196NongrowthAdjacency.VoneNextModeClassification.CompleteModeHistory t L a b c w u z mode d e K ↔
    (PreviousColumnRow t L d e K mode ∧
  b=1 ∧ c=0 ∧ mode+a=1 ∧
  ((mode=0 ∧ CompleteNongrowingHistory t L a b c w u z d e K) ∨
    (mode=1 ∧ VoneNextGrowingHistory t L a b c w u z d e K))) := by rfl
