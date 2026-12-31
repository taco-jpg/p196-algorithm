import P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary
open P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion
open P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[9,16,12,7,2,18]) :
    TwelveFlatSourceHistory t W d := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection.actual_twelve_two_eighteen_history t W d room can word

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : TwelveModeHistory t W d e K mode Y) :
    NoElevenPhysicalHistory t W d e K mode Y := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection.twelve_mode_forget t W d e K mode Y history

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : NoElevenPhysicalHistory t W d e K mode Y) :
    TwelveModeHistory t W d e K mode Y := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection.refine_supplied_twelve_mode t W d e K mode Y history

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,Y+9]) :
    TwelveModeHistory t W d e K mode Y := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection.supplied_lower_third_twelve_mode_history t W d e K mode Y history sourceRoom targetRoom lo hi word

example  : P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection.incomingRows = (
  [[4,18,5,13,10],[18,7,5,2,0],[18,7,5,11,0],[18,7,5,11,9],
   [18,7,14,2,0],[18,7,14,11,0],[18,7,14,11,9],
   [18,16,5,2,0],[18,16,5,11,0],[18,16,5,11,9],
   [18,16,14,2,0],[18,16,14,11,0],[18,16,14,11,9]]) := by
  rfl

example (t W : Nat) (d : Nat → Nat)  : P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection.TwelveFlatSourceHistory t W d ↔ (
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 6=[9,16,12,7,2,18] ∧ 7≤W ∧
  ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
    wordPrefix (columnSum e K) 6=[4,18,5,13,10,18] ∧
    DecimalDigits.carry (columnSum e K) 5=1 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-6)=1) := by
  rfl

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)  : P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection.TwelveModeHistory t W d e K mode Y ↔ (
  NoElevenPhysicalHistory t W d e K mode Y ∧
  (columnSum e K 2=12 → columnSum e K 4=2 → columnSum e K 5=18 →
    TwelveFlatSourceHistory (t-1) K e)) := by
  rfl

#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection.actual_twelve_two_eighteen_history
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection.twelve_mode_forget
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection.refine_supplied_twelve_mode
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection.supplied_lower_third_twelve_mode_history
