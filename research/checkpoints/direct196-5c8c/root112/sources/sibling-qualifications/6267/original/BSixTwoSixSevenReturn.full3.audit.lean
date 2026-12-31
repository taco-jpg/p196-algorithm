import P196.Direct196Overflow.BSixTwoSixSevenReturn
namespace Direct196Overflow.BSixTwoSixSevenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice (prefix_four)
open Actual196FourteenSourceEighteenZeroReturn (actual_nongrowing_four_relation)
open BOneTenElevenOneReturn (OneTenElevenOneEarlierAt previous_one_ten_eleven_one)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000


example
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[3,1,3,3]) :
    ThreeOneThreeThreeEarlierAt t n d :=
  previous_three_one_three_three t n d room can head

example
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[6,2,6,7]) :
    SixTwoSixSevenEarlierAt t n d :=
  previous_six_two_six_seven t n d room can head

example
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[6,2,6,7]) : 10≤n :=
  actual_six_two_six_seven_width t n d room can head

#check (ThreeOneThreeThreeEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    ThreeOneThreeThreeEarlierAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[3,1,3,3] ∧
  10≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    10≤R ∧ 4≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 4=[1,10,11,1] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=0 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,0,-1,true⟩ ∧
    NoOverflow [3,1,3,3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    OneTenElevenOneEarlierAt (t-1) R r) := rfl

#check (SixTwoSixSevenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    SixTwoSixSevenEarlierAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[6,2,6,7] ∧
  10≤n ∧ 6≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    10≤R ∧ 5≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 4=[3,1,3,3] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,1,-1,true⟩ ∧
    NoOverflow [6,2,6,7] (wordPrefix (columnSum r R) 4) 0 0 ∧
    ThreeOneThreeThreeEarlierAt (t-1) R r) := rfl

#print axioms Direct196Overflow.BSixTwoSixSevenReturn.previous_three_one_three_three
#print axioms Direct196Overflow.BSixTwoSixSevenReturn.previous_six_two_six_seven
#print axioms Direct196Overflow.BSixTwoSixSevenReturn.actual_six_two_six_seven_width
#print axioms Direct196Overflow.BSixTwoSixSevenReturn.ThreeOneThreeThreeEarlierAt
#print axioms Direct196Overflow.BSixTwoSixSevenReturn.SixTwoSixSevenEarlierAt
end Direct196Overflow.BSixTwoSixSevenReturn
