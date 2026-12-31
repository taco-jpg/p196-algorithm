import P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory
open P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (history : TwelveThreeFlatHistory t W d) :
    TwelveFlatSourceHistory t W d := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory.twelve_three_flat_forget t W d history

example
    (t W : Nat) (d : Nat → Nat) (history : TwelveFlatSourceHistory t W d) :
    TwelveThreeFlatHistory t W d := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory.refine_supplied_twelve_flat_history t W d history

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : TwelvePhysicalChainHistory t W d e K mode Y) :
    TwelveModeHistory t W d e K mode Y := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory.twelve_physical_chain_forget t W d e K mode Y history

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : TwelveModeHistory t W d e K mode Y) :
    TwelvePhysicalChainHistory t W d e K mode Y := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory.refine_supplied_twelve_physical_chain t W d e K mode Y history

example (t W : Nat) (d : Nat → Nat)  : P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory.TwelveThreeFlatHistory t W d ↔ (
  TwelveFlatSourceHistory t W d ∧
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 6=[9,16,12,7,2,18] ∧ 7≤W ∧
  ∃ a A, PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[4,18,5,13,10,18] ∧
    DecimalDigits.carry (columnSum a A) 5=1 ∧
    DecimalDigits.carry (columnSum a A) (A-5)=1 ∧
    DecimalDigits.carry (columnSum a A) (A-6)=1 ∧
  ∃ b B, PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[2,9,2,16,14,18] ∧
    DecimalDigits.carry (columnSum b B) 5=1 ∧
    DecimalDigits.carry (columnSum b B) (B-5)=1 ∧
    DecimalDigits.carry (columnSum b B) (B-6)=1 ∧
  ∃ c C, PreviousColumnRow ((t-1)-1) B b c C 0 ∧ C=B ∧
    wordPrefix (columnSum c C) 6=[1,4,11,7,17,8] ∧
    DecimalDigits.carry (columnSum c C) 5=1 ∧
    DecimalDigits.carry (columnSum c C) (C-5)=0 ∧
    DecimalDigits.carry (columnSum c C) (C-6)=1 ∧
    ActualTwoStepHistory (((t-1)-1)-1) C c 0) := by
  rfl

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)  : P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory.TwelvePhysicalChainHistory t W d e K mode Y ↔ (
  TwelveModeHistory t W d e K mode Y ∧
  (columnSum e K 2=12 → columnSum e K 4=2 → columnSum e K 5=18 →
    TwelveThreeFlatHistory (t-1) K e)) := by
  rfl

#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory.twelve_three_flat_forget
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory.refine_supplied_twelve_flat_history
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory.twelve_physical_chain_forget
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory.refine_supplied_twelve_physical_chain
