import P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneFourThreeLowGrowingProfile
open P196.Actual196NongrowthAdjacency.OneFourThreeLowZeroHistory
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory
set_option autoImplicit false
set_option Elab.async false

#check @P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory.extend_same_four_thirteen_root_history
example
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat)
    (newFifth : b+c=1) (room : 8≤W)
    (previousE : PreviousColumnRow t W d e K 1) (width : K+1=W)
    (profile : LowGrowingZeroSources b c (wordPrefix (columnSum e K) 5))
    (previousF : PreviousColumnRow (t-1) K e f K 0) :
    FourThirteenRootHistory t W b c d e K f :=
  P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory.extend_same_four_thirteen_root_history t W b c d e K f newFifth room previousE width profile previousF
#print axioms P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory.extend_same_four_thirteen_root_history

#check @P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory.actual_one_four_three_four_thirteen_history
example
    (t W b c : Nat) (d : Nat → Nat)
    (bBit : b<2) (cBit : c<2) (newFifth : b+c=1)
    (room : 8≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,4,3,7+b,10+2*b+c]) :
    ∃ e K f, FourThirteenRootHistory t W b c d e K f :=
  P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory.actual_one_four_three_four_thirteen_history t W b c d bBit cBit newFifth room can word
#print axioms P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory.actual_one_four_three_four_thirteen_history

example
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory.FourThirteenRootHistory t W b c d e K f ↔
      ((PreviousColumnRow t W d e K 1 ∧ K+1=W ∧
    LowGrowingZeroSources b c (wordPrefix (columnSum e K) 5) ∧
    PreviousColumnRow (t-1) K e f K 0) ∧
  ∃ r z h, FourThirteenTwoStepHistory (t-1) K e f h b r z) := Iff.rfl

example (b c : Nat) (s : List Nat) :
    P196.Actual196NongrowthAdjacency.OneFourThreeLowZeroHistory.LowGrowingZeroSources b c s ↔
      (LowThirdGrowingSources b c s ∧
  ∃ r z, r≤1 ∧ z≤1 ∧ s=[10,3,0,7+b+9*r,3+b+c+9*z]) := Iff.rfl

example
    (t L : Nat) (d e f : Nat → Nat) (b r z : Nat) :
    P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory.FourThirteenTwoStepHistory t L d e f b r z ↔
      (b<2 ∧ r≤1 ∧ z≤1 ∧
  Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[10,3,0,7+b+9*r,4+9*z] ∧
  PreviousColumnRow t L d e L 0 ∧
  wordPrefix (columnSum e L) 5=[5,1,10,(6+b+9*r)/2,2+4*z+10*((b+r)%2)] ∧
  PreviousColumnRow (t-1) L e f L 0 ∧
  wordPrefix (columnSum f L) 5=[2,10,14,11+2*r,5*b+5*r+2*z]) := Iff.rfl

example (b c : Nat) (s : List Nat) :
    P196.Actual196NongrowthAdjacency.OneFourThreeLowGrowingProfile.LowThirdGrowingSources b c s ↔
      (b<2 ∧ c<2 ∧ (b=0 → c=1) ∧
  ∃ p q r z, p≤1 ∧ q≤1 ∧ r≤1 ∧ z≤1 ∧ q≤p ∧
    s=[10,3+9*p,9*q,7+b+9*r,3+b+c+9*z]) := Iff.rfl

