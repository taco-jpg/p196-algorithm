import P196.Direct196Overflow.BTwoFourteenTwelveSixReturn
namespace Direct196Overflow.BTwoFourteenTwelveSixReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four image_four actual_width_four_positive
   actual_width_five_three short_forward_nongrowing growing_four_frame
   growing_actual_interior_balance growing_actual_equal_balance)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction (growing_output_bounds)
open Actual196BSecondNongrowingRootOneLowFourStepMode
  (actual_head_one_growing_predecessor)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000


example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,7,6,3]) :
    OneSevenSixThreeEarlierAt t n d :=
  previous_one_seven_six_three t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[2,14,12,6]) :
    TwoFourteenTwelveSixEarlierAt t n d :=
  previous_two_fourteen_twelve_six t n d can head

#check (OneSevenSixThreeEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    OneSevenSixThreeEarlierAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[1,7,6,3] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a b c f : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R+1=n ∧ 7≤R ∧ 3≤t-1 ∧ a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧ b≤a ∧ b≤c ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    wordPrefix (columnSum r R) 4=[10,6+9*a,9*b,3+9*c] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
    carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=c ∧
    carry (columnSum r R) 4=c ∧ carry (columnSum r R) (R-4)=f ∧
    actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat a,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((6+9*a+b)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,b,c,Int.ofNat ((9*b+c)%10),true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,c,f,Int.ofNat ((3+9*c+f)%10),true⟩ ∧
    OverflowTail [7,6,3] (segment (columnSum r R) 1 3) 10 1 1 ∧
    (R=7 → c=1 ∧ f=b) ∧ (R=8 → f=c)) := rfl

#check (TwoFourteenTwelveSixEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    TwoFourteenTwelveSixEarlierAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[2,14,12,6] ∧
  8≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 8≤R ∧ 4≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 4=[1,7,6,3] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=0 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,0,-1,true⟩ ∧
    NoOverflow [2,14,12,6] (wordPrefix (columnSum r R) 4) 0 0 ∧
    OneSevenSixThreeEarlierAt (t-1) R r) := rfl

#print axioms Direct196Overflow.BTwoFourteenTwelveSixReturn.previous_one_seven_six_three
#print axioms Direct196Overflow.BTwoFourteenTwelveSixReturn.previous_two_fourteen_twelve_six
#print axioms Direct196Overflow.BTwoFourteenTwelveSixReturn.OneSevenSixThreeEarlierAt
#print axioms Direct196Overflow.BTwoFourteenTwelveSixReturn.TwoFourteenTwelveSixEarlierAt
end Direct196Overflow.BTwoFourteenTwelveSixReturn
