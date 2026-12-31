import P196.Direct196Overflow.BOneFiveNineFifteenReturn
namespace Direct196Overflow.BOneFiveNineFifteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four image_four growing_four_frame actual_width_four_positive
   actual_width_five_three growing_actual_interior_balance)
open Actual196BSecondNongrowingRootOneLowFourStepMode (actual_head_one_growing_predecessor)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,5,9,15]) :
    OneFiveNineFifteenEarlierAt t n d :=
  previous_one_five_nine_fifteen t n d can head

#check (OneFiveNineFifteenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)
example (t n : Nat) (d : Nat → Nat) :
    OneFiveNineFifteenEarlierAt t n d = (
Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[1,5,9,15] ∧
  10≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R+1=n ∧ 9≤R ∧ 3≤t-1 ∧ a<2 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ wordPrefix (columnSum r R) 4=[10,4+9*a,5,9] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat a,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,a,0,Int.ofNat ((4+9*a)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,0,1,6,true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,0,1,0,true⟩ ∧
    OverflowTail [5,9,15] (segment (columnSum r R) 1 3) 10 1 1 ∧
    ((R=9 ∨ R=10) → 10≤columnSum r R 4) ∧
    (R=9 → columnSum r R 4%2=0)) := rfl

end Direct196Overflow.BOneFiveNineFifteenReturn
#print axioms Direct196Overflow.BOneFiveNineFifteenReturn.previous_one_five_nine_fifteen
#print axioms Direct196Overflow.BOneFiveNineFifteenReturn.OneFiveNineFifteenEarlierAt
