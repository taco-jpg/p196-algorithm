import P196.Direct196Overflow.BFourNineFifteenFiveElevenReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example
    (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 5=[4,9,15,5,11]) :
    _root_.Direct196Overflow.BFourNineFifteenFiveElevenReturn.FourNineFifteenFiveElevenEarlierAt t n d :=
  _root_.Direct196Overflow.BFourNineFifteenFiveElevenReturn.previous_four_nine_fifteen_five_eleven t n d room can head

example (t n : Nat) (d : Nat → Nat) :
    _root_.Direct196Overflow.BFourNineFifteenFiveElevenReturn.FourNineFifteenFiveElevenEarlierAt t n d =
    (Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 5=[4,9,15,5,11] ∧
  10≤n ∧ 4≤t ∧
  ∃ (r : Nat → Nat) (R u f : Nat),
    u<2 ∧ f<2 ∧
    Canonical (orbit 196 (t-1)) r R ∧
    Admissible R (columnSum r R) ∧
    9≤R ∧ R+1=n ∧ 3≤t-1 ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    wordPrefix (columnSum r R) 5=[13,5,9,15,5+9*u] ∧
    SevenColumn.OverflowTail [9,15,5,11]
      (segment (columnSum r R) 1 4) 13 1 1 ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
    carry (columnSum r R) 4=1 ∧ carry (columnSum r R) (R-4)=u ∧
    carry (columnSum r R) 5=u ∧ carry (columnSum r R) (R-5)=f ∧
    SevenColumn.carry (5+9*u) f=u ∧
    actualState R (columnSum r R) 1=⟨1,1,0,3,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,0,1,6,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,0,1,0,true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,1,u,Int.ofNat (5+u),true⟩ ∧
    actualState R (columnSum r R) 5=
      ⟨1,u,f,Int.ofNat ((5+9*u+f)%10),true⟩ ∧
    (R=9 → u=1 ∧ f=1) ∧ (R=10 → f=u) ∧
    columnSum d n 5=
      (columnSum r R 5+u)%10+(5+9*u+f)%10) := rfl

#print axioms Direct196Overflow.BFourNineFifteenFiveElevenReturn.previous_four_nine_fifteen_five_eleven
#print axioms Direct196Overflow.BFourNineFifteenFiveElevenReturn.FourNineFifteenFiveElevenEarlierAt
