import P196.Direct196Overflow.BTenEighteenElevenNineReturn
namespace Direct196Overflow.BTenEighteenElevenNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_four actual_width_five_three)
open Actual196FourteenSourceEighteenZeroReturn
  (mode_ten_eighteen_four actual_nongrowing_four_relation)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000


example
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,18,11,9]) :
    TenEighteenElevenNineEarlierAt t n d :=
  previous_ten_eighteen_eleven_nine t n d room can head

#check (TenEighteenElevenNineEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    TenEighteenElevenNineEarlierAt t n d = (
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[10,18,11,9] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 8≤R ∧ 3≤t-1 ∧ a<2 ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    NoOverflow [10,18,11,9] (wordPrefix (columnSum r R) 4) 0 0 ∧
    wordPrefix (columnSum r R) 4=[5,9,5,9+5*a] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
    carry (columnSum r R) 4=a ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,a,1,-1,true⟩ ∧
    (a=0 → 9≤R)) := rfl

#print axioms Direct196Overflow.BTenEighteenElevenNineReturn.previous_ten_eighteen_eleven_nine
#print axioms Direct196Overflow.BTenEighteenElevenNineReturn.TenEighteenElevenNineEarlierAt
end Direct196Overflow.BTenEighteenElevenNineReturn
