import P196.Direct196Overflow.BTwelveFourTwelveSelectedReturn
namespace Direct196Overflow.BTwelveFourTwelveSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice (prefix_four)
open Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation mode_twelve_four)
open BSixTwoSixSevenReturn (SixTwoSixSevenEarlierAt previous_six_two_six_seven)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000


example
    (t n f : Nat) (d : Nat → Nat) (room : 5≤n) (fbit : f<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[12,4,12,6+9*f]) :
    f=1 ∧ TwelveFourTwelveFifteenEarlierAt t n d :=
  previous_twelve_four_twelve_six_family t n f d room fbit can head

example
    (t n f : Nat) (d : Nat → Nat) (room : 5≤n) (fbit : f<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[12,4,12,6+9*f]) : f=1 ∧ 10≤n :=
  actual_twelve_four_twelve_six_family_selected t n f d room fbit can head

#check (TwelveFourTwelveFifteenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    TwelveFourTwelveFifteenEarlierAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[12,4,12,15] ∧
  10≤n ∧ 7≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    10≤R ∧ 6≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 4=[6,2,6,7] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,1,-1,true⟩ ∧
    NoOverflow [12,4,12,15] (wordPrefix (columnSum r R) 4) 0 0 ∧
    SixTwoSixSevenEarlierAt (t-1) R r) := rfl

#print axioms Direct196Overflow.BTwelveFourTwelveSelectedReturn.previous_twelve_four_twelve_six_family
#print axioms Direct196Overflow.BTwelveFourTwelveSelectedReturn.actual_twelve_four_twelve_six_family_selected
#print axioms Direct196Overflow.BTwelveFourTwelveSelectedReturn.TwelveFourTwelveFifteenEarlierAt
end Direct196Overflow.BTwelveFourTwelveSelectedReturn
