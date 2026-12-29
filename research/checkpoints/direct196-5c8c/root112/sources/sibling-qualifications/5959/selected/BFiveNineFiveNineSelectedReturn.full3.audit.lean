import P196.Direct196Overflow.BFiveNineFiveNineSelectedReturn
namespace Direct196Overflow.BFiveNineFiveNineSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat)
    (history : _root_.Direct196Overflow.BFiveNineFiveNineReturn.FiveNineFiveNineEarlierAt t n d) :
    FiveNineFiveNineSelectedAt t n d :=
  refine_five_nine_five_nine t n d history

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,9,5,9]) :
    FiveNineFiveNineSelectedAt t n d :=
  previous_five_nine_five_nine_selected t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (history : FiveNineFiveNineSelectedAt t n d) :
    _root_.Direct196Overflow.BFiveNineFiveNineReturn.FiveNineFiveNineEarlierAt t n d :=
  selected_preserves_five_nine_five_nine t n d history

#check (FiveNineFiveNineSelectedAt : Nat → Nat → (Nat → Nat) → Prop)
example (t n : Nat) (d : Nat → Nat) :
    FiveNineFiveNineSelectedAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[5,9,5,9] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
     7≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
     (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
     _root_.Direct196Overflow.BFiveNineFiveNineReturn.FiveNineFiveNineIncomingAt n R (columnSum r R)) ∧
    (carry (columnSum r R) R=1 → carry (columnSum r R) (R-1)=1)) := rfl

#print axioms Direct196Overflow.BFiveNineFiveNineSelectedReturn.FiveNineFiveNineSelectedAt
#print axioms Direct196Overflow.BFiveNineFiveNineSelectedReturn.refine_five_nine_five_nine
#print axioms Direct196Overflow.BFiveNineFiveNineSelectedReturn.previous_five_nine_five_nine_selected
#print axioms Direct196Overflow.BFiveNineFiveNineSelectedReturn.selected_preserves_five_nine_five_nine
end Direct196Overflow.BFiveNineFiveNineSelectedReturn
