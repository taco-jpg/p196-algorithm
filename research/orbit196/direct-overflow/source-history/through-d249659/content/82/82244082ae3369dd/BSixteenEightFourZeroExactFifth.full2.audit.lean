import P196.Direct196Overflow.BSixteenEightFourZeroExactFifth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Direct196Overflow.BTenNineZeroFourHistory
open Direct196Overflow.BSixteenEightFourZeroFifth

#check (@Direct196Overflow.BSixteenEightFourZeroExactFifth.shared_fifth_scalar_forced :
  ∀ (v u x y z a0 b0 a1 b1 a2 b2 f g : Nat)
    (lower : 5≤v) (upper : v≤9) (fb : f<2) (gb : g<2)
    (emission : u=v+4+f) (reverse : f=(v+g)/10)
    (c0 : acceptedExact16840Ten[NgCell] u 0 1 x a0 b0)
    (c1 : acceptedExact16840Ten[NgCell] x 1 0 y a1 b1)
    (c2 : acceptedExact16840Ten[NgCell] y 0 0 z a2 b2)
    (last : z≤9),
    v=6 ∧ u=10 ∧ f=0)

#check (@Direct196Overflow.BSixteenEightFourZeroExactFifth.actual_sixteen_eight_four_zero_exact_fifths :
  ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[16,8,4,0] →
    Direct196Overflow.BSixteenEightFourZeroExactFifth.ExactLowBranchFifthsAt t n d)

#check (@Direct196Overflow.BSixteenEightFourZeroExactFifth.ExactLowBranchFifthsAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    Direct196Overflow.BSixteenEightFourZeroExactFifth.ExactLowBranchFifthsAt t n d =
  (  LowBranchFifthsAt t n d ∧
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
    columnSum w J 4=columnSum v R 4-3+9*h ∧ carry (columnSum w J) 5=h ∧
    columnSum v R 4=6 ∧ columnSum u n 4=10 ∧
    carry (columnSum v R) (R-4)=0 ∧
    wordPrefix (columnSum u n) 5=[1,0,10,4,10] ∧
    wordPrefix (columnSum v R) 5=[10,9,0,4,6] ∧
    wordPrefix (columnSum w J) 5=[9,9,10,3+9*b,3+9*h]) := rfl

#print axioms Direct196Overflow.BSixteenEightFourZeroExactFifth.shared_fifth_scalar_forced
#print axioms Direct196Overflow.BSixteenEightFourZeroExactFifth.actual_sixteen_eight_four_zero_exact_fifths
#print axioms Direct196Overflow.BSixteenEightFourZeroExactFifth.ExactLowBranchFifthsAt
