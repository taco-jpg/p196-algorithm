import P196.Direct196Overflow.BFiveNineFiveNineReturn
namespace Direct196Overflow.BFiveNineFiveNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_four image_four growing_four_frame growing_actual_interior_balance
   actual_width_five_three nongrowing_prefix)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,9,5,9]) :
    FiveNineFiveNineEarlierAt t n d :=
  previous_five_nine_five_nine t n d can head

#check (FiveNineFiveNineIncomingAt : Nat → Nat → (Nat → Nat) → Prop)
example (n R : Nat) (q : Nat → Nat) :
    FiveNineFiveNineIncomingAt n R q = (
  ((R=n ∧ carry q R=0 ∧ ∃ a b : Nat, a<2 ∧ b<2 ∧ b≤a ∧
    wordPrefix q 4=[2,9+5*a,12,14-10*a+5*b] ∧
    carry q 1=0 ∧ carry q (R-1)=1 ∧
    carry q 2=a ∧ carry q (R-2)=1 ∧
    carry q 3=1 ∧ carry q (R-3)=1-a ∧
    carry q 4=1-a+b ∧ carry q (R-4)=0 ∧
    actualState R q 1=⟨0,0,1,-1,true⟩ ∧
    actualState R q 2=⟨0,a,1,-1,true⟩ ∧
    actualState R q 3=⟨0,1,1-a,-1,true⟩ ∧
    actualState R q 4=⟨0,1-a+b,0,-1,true⟩ ∧
    (R=8 → a=1 ∧ b=0) ∧
    NoOverflow [5,9,5,9] (wordPrefix q 4) 0 0) ∨
   (R+1=n ∧ carry q R=1 ∧ ∃ a b c f : Nat, a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧
    wordPrefix q 4=[14,4+9*a,1+9*b,8+9*c] ∧
    carry q 1=1 ∧ carry q (R-1)=a ∧
    carry q 2=a ∧ carry q (R-2)=b ∧
    carry q 3=b ∧ carry q (R-3)=c ∧
    carry q 4=c ∧ carry q (R-4)=f ∧
    SevenColumn.carry (8+9*c) f=c ∧
    actualState R q 1=⟨1,1,a,Int.ofNat (4+a),true⟩ ∧
    actualState R q 2=⟨1,a,b,Int.ofNat ((4+9*a+b)%10),true⟩ ∧
    actualState R q 3=⟨1,b,c,Int.ofNat ((1+9*b+c)%10),true⟩ ∧
    actualState R q 4=⟨1,c,f,Int.ofNat ((8+9*c+f)%10),true⟩ ∧
    (R=7 → c=0 ∧ f=b) ∧ (R=8 → f=c) ∧
    OverflowTail [9,5,9] (segment q 1 3) 14 1 1))) := rfl

#check (FiveNineFiveNineEarlierAt : Nat → Nat → (Nat → Nat) → Prop)
example (t n : Nat) (d : Nat → Nat) :
    FiveNineFiveNineEarlierAt t n d = (
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[5,9,5,9] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    FiveNineFiveNineIncomingAt n R (columnSum r R)) := rfl

#print axioms Direct196Overflow.BFiveNineFiveNineReturn.FiveNineFiveNineIncomingAt
#print axioms Direct196Overflow.BFiveNineFiveNineReturn.FiveNineFiveNineEarlierAt
#print axioms Direct196Overflow.BFiveNineFiveNineReturn.previous_five_nine_five_nine
end Direct196Overflow.BFiveNineFiveNineReturn
