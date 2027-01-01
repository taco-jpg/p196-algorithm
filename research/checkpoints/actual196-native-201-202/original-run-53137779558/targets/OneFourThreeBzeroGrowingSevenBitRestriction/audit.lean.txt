import P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenBitRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenThirdModeHistory
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction
open P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory
open P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenHistory
open P196.Actual196NongrowthAdjacency.OneFourThreeLowGrowingProfile
open P196.Actual196NongrowthAdjacency.OneFourThreeLowZeroHistory
open P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory
open P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenBitRestriction
set_option autoImplicit false
set_option Elab.async false

example
    (t L : Nat) (d e : Nat → Nat) (K : Nat)
    (complete : GrowingSevenHistory t L d e K) :
    GrowingSevenBitHistory t L d e K := by
  exact P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenBitRestriction.refine_same_growing_seven_bit_history t L d e K complete
#print axioms P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenBitRestriction.refine_same_growing_seven_bit_history

example
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat)
    (complete : GrowingSevenRootHistory t W b c d e K f) :
    GrowingSevenBitRootHistory t W b c d e K f := by
  exact P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenBitRestriction.extend_same_bzero_growing_seven_bit_root_history t W b c d e K f complete
#print axioms P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenBitRestriction.extend_same_bzero_growing_seven_bit_root_history

example (t L : Nat) (d e : Nat → Nat) (K : Nat) :
  GrowingSevenBitHistory t L d e K ↔
    (GrowingSevenHistory t L d e K ∧
  ∀ v w u, v<2 → w<2 → u<2 → u≤w →
    wordPrefix (columnSum e K) 5=[11,8,6+9*v,7+9*w,9*u] → v=1) := by rfl

example (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) :
  GrowingSevenBitRootHistory t W b c d e K f ↔
    (GrowingSevenRootHistory t W b c d e K f ∧
  ∃ r z h g J mode,
    FourThirteenTwoStepHistory (t-1) K e f h b r z ∧
    ThirdModeHistory (((t-1)-1)-1) K b r z h g J mode ∧
    (b=0 → mode=1 →
      GrowingSevenBitHistory (((t-1)-1)-1) K h g J)) := by rfl

example (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) :
  GrowingSevenRootHistory t W b c d e K f ↔
    (ThirdModeRootHistory t W b c d e K f ∧
  ∃ r z h g J mode,
    FourThirteenTwoStepHistory (t-1) K e f h b r z ∧
    ThirdModeHistory (((t-1)-1)-1) K b r z h g J mode ∧
    (b=0 → mode=1 →
      GrowingSevenHistory (((t-1)-1)-1) K h g J)) := by rfl

example
    (t L b r z : Nat) (d e : Nat → Nat) (K mode : Nat) :
    P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction.ThirdModeHistory t L b r z d e K mode ↔
      (b<2 ∧ r≤1 ∧ z≤1 ∧
  Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[2,10,14,11+2*r,5*b+5*r+2*z] ∧
  PreviousColumnRow t L d e K mode ∧ mode<2 ∧
  (mode=0 → K=L ∧
    wordPrefix (columnSum e K) 5=[1,5,7,5+r,10+(5*b+5*r+2*z)/2] ∧
    (b=1 → r=0 ∧ z=0)) ∧
  (mode=1 → K+1=L ∧ (b=0 → r=1 ∧ z=1))) := Iff.rfl

example
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenThirdModeHistory.ThirdModeRootHistory t W b c d e K f ↔
      (FourThirteenRootHistory t W b c d e K f ∧
  ∃ r z h g J mode,
    FourThirteenTwoStepHistory (t-1) K e f h b r z ∧
    ThirdModeHistory (((t-1)-1)-1) K b r z h g J mode) := Iff.rfl

example
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory.FourThirteenRootHistory t W b c d e K f ↔
      ((PreviousColumnRow t W d e K 1 ∧ K+1=W ∧
    LowGrowingZeroSources b c (wordPrefix (columnSum e K) 5) ∧
    PreviousColumnRow (t-1) K e f K 0) ∧
  ∃ r z h, FourThirteenTwoStepHistory (t-1) K e f h b r z) := Iff.rfl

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
    P196.Actual196NongrowthAdjacency.OneFourThreeLowZeroHistory.LowGrowingZeroSources b c s ↔
      (LowThirdGrowingSources b c s ∧
  ∃ r z, r≤1 ∧ z≤1 ∧ s=[10,3,0,7+b+9*r,3+b+c+9*z]) := Iff.rfl

example (b c : Nat) (s : List Nat) :
    P196.Actual196NongrowthAdjacency.OneFourThreeLowGrowingProfile.LowThirdGrowingSources b c s ↔
      (b<2 ∧ c<2 ∧ (b=0 → c=1) ∧
  ∃ p q r z, p≤1 ∧ q≤1 ∧ r≤1 ∧ z≤1 ∧ q≤p ∧
    s=[10,3+9*p,9*q,7+b+9*r,3+b+c+9*z]) := Iff.rfl

example (t L : Nat) (d e : Nat → Nat) (K : Nat) :
  GrowingSevenHistory t L d e K ↔
    (Canonical (orbit 196 t) d L ∧ 6≤L ∧
  wordPrefix (columnSum d L) 5=[2,10,14,13,7] ∧
  PreviousColumnRow t L d e K 1 ∧ K+1=L ∧ 6≤K ∧
  OverflowTail [10,14,13,7] (segment (columnSum e K) 1 4) 11 1 1 ∧
  ∃ v w u, v<2 ∧ w<2 ∧ u<2 ∧ u≤w ∧
    wordPrefix (columnSum e K) 5=[11,8,6+9*v,7+9*w,9*u] ∧
    ∃ f H, PreviousColumnRow (t-1) K e f H 0 ∧ H=K) := by rfl

example (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
  PreviousColumnRow t L d e K mode ↔
    (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=mode) := by rfl
