import P196.Direct196Overflow.BFiveNineFiveFourteenReturn
namespace Direct196Overflow.BFiveNineFiveFourteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_four actual_width_five_three short_forward_nongrowing)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000


example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,9,5,14]) :
    FiveNineFiveFourteenEarlierAt t n d :=
  previous_five_nine_five_fourteen t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,9,5,14]) : 7≤n :=
  actual_five_nine_five_fourteen_width t n d can head

#check (FiveNineFiveFourteenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    FiveNineFiveFourteenEarlierAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[5,9,5,14] ∧
  7≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ a<2 ∧
    wordPrefix (columnSum r R) 4=[2,9+5*a,12,16-10*a] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1-a ∧
    carry (columnSum r R) 4=1-a ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,a,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,1-a,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,1-a,1,-1,true⟩ ∧
    NoOverflow [5,9,5,14] (wordPrefix (columnSum r R) 4) 0 0) := rfl

#print axioms Direct196Overflow.BFiveNineFiveFourteenReturn.previous_five_nine_five_fourteen
#print axioms Direct196Overflow.BFiveNineFiveFourteenReturn.actual_five_nine_five_fourteen_width
#print axioms Direct196Overflow.BFiveNineFiveFourteenReturn.FiveNineFiveFourteenEarlierAt
end Direct196Overflow.BFiveNineFiveFourteenReturn
