import P196.Direct196Overflow.BTenSixZeroFourthReturn
namespace Direct196Overflow.BTenSixZeroFourthReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_four image_four overflow_uncons growing_four_frame growing_prefix_frame
   actual_width_five_three)
open Actual196FourteenSourceEighteenZeroReturn (actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n c : Nat) (d : Nat → Nat) (bit : c<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,6,0,3+9*c]) :
    c=0 ∧ TenSixZeroThreeEarlierAt t n d :=
  previous_ten_six_zero_three_or_twelve t n c d bit can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,6,0,12]) : False :=
  actual_ten_six_zero_twelve_impossible t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,6,0,3]) :
    TenSixZeroThreeEarlierAt t n d :=
  previous_ten_six_zero_three t n d can head

#check (TenSixZeroThreeEarlierAt : Nat → Nat → (Nat → Nat) → Prop)
example (t n : Nat) (d : Nat → Nat) :
    TenSixZeroThreeEarlierAt t n d = (
Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[10,6,0,3] ∧
  9≤n ∧ 6≤t ∧ ∃ (r : Nat → Nat) (R : Nat) (s : Nat → Nat) (S : Nat)
    (u : Nat → Nat) (U : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 9≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 4=[5,3,0,1] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,1,-1,true⟩ ∧
    NoOverflow [10,6,0,3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    Canonical (orbit 196 (t-2)) s S ∧ Admissible S (columnSum s S) ∧
    S=R ∧ 9≤S ∧ 3≤t-2 ∧ nextWidth (columnSum s S) S=R ∧
    (∀ i,i<R → nextColumns (columnSum s S) S i=columnSum r R i) ∧
    carry (columnSum s S) S=0 ∧ wordPrefix (columnSum s S) 4=[2,11,9,10] ∧
    carry (columnSum s S) 1=0 ∧ carry (columnSum s S) (S-1)=1 ∧
    carry (columnSum s S) 2=1 ∧ carry (columnSum s S) (S-2)=1 ∧
    carry (columnSum s S) 3=1 ∧ carry (columnSum s S) (S-3)=1 ∧
    carry (columnSum s S) 4=1 ∧ carry (columnSum s S) (S-4)=0 ∧
    actualState S (columnSum s S) 1=⟨0,0,1,-1,true⟩ ∧
    actualState S (columnSum s S) 2=⟨0,1,1,-1,true⟩ ∧
    actualState S (columnSum s S) 3=⟨0,1,1,-1,true⟩ ∧
    actualState S (columnSum s S) 4=⟨0,1,0,-1,true⟩ ∧
    NoOverflow [5,3,0,1] (wordPrefix (columnSum s S) 4) 0 0 ∧
    Canonical (orbit 196 (t-3)) u U ∧ Admissible U (columnSum u U) ∧
    U=S ∧ 9≤U ∧ 3≤t-3 ∧ nextWidth (columnSum u U) U=S ∧
    (∀ i,i<S → nextColumns (columnSum u U) U i=columnSum s S i) ∧
    carry (columnSum u U) U=0 ∧ wordPrefix (columnSum u U) 4=[1,5,9,15] ∧
    carry (columnSum u U) 1=0 ∧ carry (columnSum u U) (U-1)=0 ∧
    carry (columnSum u U) 2=0 ∧ carry (columnSum u U) (U-2)=1 ∧
    carry (columnSum u U) 3=0 ∧ carry (columnSum u U) (U-3)=1 ∧
    carry (columnSum u U) 4=1 ∧ carry (columnSum u U) (U-4)=0 ∧
    actualState U (columnSum u U) 1=⟨0,0,0,-1,true⟩ ∧
    actualState U (columnSum u U) 2=⟨0,0,1,-1,true⟩ ∧
    actualState U (columnSum u U) 3=⟨0,0,1,-1,true⟩ ∧
    actualState U (columnSum u U) 4=⟨0,1,0,-1,true⟩ ∧
    NoOverflow [2,11,9,10] (wordPrefix (columnSum u U) 4) 0 0) := rfl

end Direct196Overflow.BTenSixZeroFourthReturn

#print axioms Direct196Overflow.BTenSixZeroFourthReturn.previous_ten_six_zero_three_or_twelve
#print axioms Direct196Overflow.BTenSixZeroFourthReturn.actual_ten_six_zero_twelve_impossible
#print axioms Direct196Overflow.BTenSixZeroFourthReturn.previous_ten_six_zero_three
#print axioms Direct196Overflow.BTenSixZeroFourthReturn.TenSixZeroThreeEarlierAt
