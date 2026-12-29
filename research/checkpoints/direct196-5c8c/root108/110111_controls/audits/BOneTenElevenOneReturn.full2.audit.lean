import P196.Direct196Overflow.BOneTenElevenOneReturn
namespace Direct196Overflow.BOneTenElevenOneReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four image_four actual_width_four_positive
   actual_width_five_three growing_four_frame growing_actual_interior_balance)
open Actual196BSecondNongrowingRootOneLowFourStepMode
  (actual_head_one_growing_predecessor)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,10,11,1]) :
    OneTenElevenOneEarlierAt t n d :=
  previous_one_ten_eleven_one t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,10,11,1]) : 10≤n :=
  actual_one_ten_eleven_one_width t n d can head

#check (OneTenElevenOneEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    OneTenElevenOneEarlierAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[1,10,11,1] ∧
  10≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    9≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    wordPrefix (columnSum r R) 4=[10,18,11,9] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=1 ∧ carry (columnSum r R) (R-4)=0 ∧
    actualState R (columnSum r R) 1=⟨1,1,1,1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,1,9,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,1,0,1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,1,0,9,true⟩ ∧
    OverflowTail [10,11,1] (segment (columnSum r R) 1 3) 10 1 1) := rfl

#print axioms Direct196Overflow.BOneTenElevenOneReturn.previous_one_ten_eleven_one
#print axioms Direct196Overflow.BOneTenElevenOneReturn.actual_one_ten_eleven_one_width
#print axioms Direct196Overflow.BOneTenElevenOneReturn.OneTenElevenOneEarlierAt
end Direct196Overflow.BOneTenElevenOneReturn
