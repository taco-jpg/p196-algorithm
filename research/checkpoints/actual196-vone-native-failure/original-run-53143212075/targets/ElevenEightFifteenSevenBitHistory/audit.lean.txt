import P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
open P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory
set_option autoImplicit false
set_option Elab.async false

example
    (w u : Nat) (wBit : w<2) (uBit : u<2) (s : List Nat)
    (history : OverflowTail [8,11,10+w,7+2*w+u] s 10 1 1) :
    ∃ a b c z, a<2 ∧ b<2 ∧ c<2 ∧ z<2 ∧
      s=[7+9*a,4+9*b,6+w+9*c,1+w+u+9*z] := by
  exact P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory.vone_growing_source w u wBit uBit s history
#print axioms P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory.vone_growing_source

example
    (t L w u : Nat) (d e : Nat → Nat) (K : Nat)
    (wBit : w<2) (uBit : u<2) (order : u≤w) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[11,8,15,7+9*w,9*u])
    (previous : PreviousColumnRow t L d e K 0) :
    VoneIncomingHistory t L w u d e K := by
  exact P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory.refine_supplied_vone_history t L w u d e K wBit uBit order room can word previous
#print axioms P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory.refine_supplied_vone_history

example
    (t L w u : Nat) (d e : Nat → Nat) (K : Nat) :
  P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory.VoneIncomingHistory t L w u d e K ↔
    (Canonical (orbit 196 t) d L ∧ 10≤L ∧ w<2 ∧ u<2 ∧ u≤w ∧
  wordPrefix (columnSum d L) 5=[11,8,15,7+9*w,9*u] ∧
  PreviousColumnRow t L d e K 0 ∧ K=L ∧
  wordPrefix (columnSum e K) 5=[5,14,7,3+5*w,10*(1-w)+4*u] ∧
  NoOverflow [11,8,15,7+9*w,9*u] (wordPrefix (columnSum e K) 5) 0 0 ∧
  ∃ f H g J h N,
    PreviousColumnRow (t-1) K e f H 0 ∧ H=K ∧
    wordPrefix (columnSum f H) 5=[2,17,3,1+3*w,15*(1-w)+2*u] ∧
    NoOverflow [5,14,7,3+5*w,10*(1-w)+4*u]
      (wordPrefix (columnSum f H) 5) 0 0 ∧
    PreviousColumnRow ((t-1)-1) H f g J 0 ∧ J=H ∧
    wordPrefix (columnSum g J) 5=[1,8,11,10+w,7+2*w+u] ∧
    NoOverflow [2,17,3,1+3*w,15*(1-w)+2*u]
      (wordPrefix (columnSum g J) 5) 0 0 ∧
    PreviousColumnRow (((t-1)-1)-1) J g h N 1 ∧ N+1=J ∧ 9≤N ∧
    OverflowTail [8,11,10+w,7+2*w+u]
      (segment (columnSum h N) 1 4) 10 1 1 ∧
    ∃ a b c z, a<2 ∧ b<2 ∧ c<2 ∧ z<2 ∧
      wordPrefix (columnSum h N) 5=[10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z]) := by rfl

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
  Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode ↔
    (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl
