import P196.Direct196Overflow.BSixteenEightFourZeroFifth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Direct196Overflow.BTenNineZeroFourHistory

#check (@Direct196Overflow.BSixteenEightFourZeroFifth.actual_sixteen_eight_four_zero_shared_fifths :
  ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[16,8,4,0] →
    Direct196Overflow.BSixteenEightFourZeroFifth.LowBranchFifthsAt t n d)

#check (@Direct196Overflow.BSixteenEightFourZeroFifth.LowBranchFifthsAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    Direct196Overflow.BSixteenEightFourZeroFifth.LowBranchFifthsAt t n d =
  (  SixteenEightFourZeroEarlierAt t n d ∧ 10≤n ∧
  ∃ (u v w : Nat → Nat) (R J b h : Nat),
    Canonical (orbit 196 (t-4)) u n ∧ OneZeroTenFourEarlierAt (t-4) n u ∧
    carry (columnSum u n) (n-4)=1 ∧
    Canonical (orbit 196 (t-5)) v R ∧ TenNineZeroFourEarlierAt (t-5) R v ∧
    R+1=n ∧ nextWidth (columnSum v R) R=n ∧ carry (columnSum v R) R=1 ∧
    (∀ i,i<n → nextColumns (columnSum v R) R i=columnSum u n i) ∧
    Canonical (orbit 196 (t-6)) w J ∧ Admissible J (columnSum w J) ∧
    8≤J ∧ J+1=R ∧ nextWidth (columnSum w J) J=R ∧ carry (columnSum w J) J=1 ∧
    (∀ i,i<R → nextColumns (columnSum w J) J i=columnSum v R i) ∧
    b<2 ∧ h<2 ∧ wordPrefix (columnSum w J) 4=[9,9,10,3+9*b] ∧
    carry (columnSum w J) 4=b ∧ carry (columnSum w J) (J-4)=h ∧
    5≤columnSum v R 4 ∧ columnSum v R 4≤9 ∧
    columnSum w J 4=columnSum v R 4-3+9*h ∧ carry (columnSum w J) 5=h) := rfl

#print axioms Direct196Overflow.BSixteenEightFourZeroFifth.actual_sixteen_eight_four_zero_shared_fifths
#print axioms Direct196Overflow.BSixteenEightFourZeroFifth.LowBranchFifthsAt
