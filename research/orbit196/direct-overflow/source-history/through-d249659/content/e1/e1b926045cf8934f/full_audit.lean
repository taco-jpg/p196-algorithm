import P196.Direct196Overflow.BFiveTwelveTenTwelveNineSelected

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (OverflowTail)
set_option autoImplicit false

example (t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 24≤t)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[5,12,10,12,9]) :
    _root_.Direct196Overflow.BFiveTwelveTenTwelveNineSelected.FiveTwelveTenTwelveNineSelectedAt t L d :=
  _root_.Direct196Overflow.BFiveTwelveTenTwelveNineSelected.actual_five_twelve_ten_twelve_nine_selected_history
    t L d room late can head

example (t L : Nat) (d : Nat → Nat) :
    _root_.Direct196Overflow.BFiveTwelveTenTwelveNineSelected.FiveTwelveTenTwelveNineSelectedAt t L d =
  (
Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[5,12,10,12,9] ∧
  10≤L ∧ 4≤t ∧
  ∃ (z : Nat → Nat) (R a b c r k : Nat),
    Canonical (orbit 196 (t-1)) z R ∧
    Admissible R (columnSum z R) ∧
    9≤R ∧
    R+1=L ∧
    3≤t-1 ∧
    nextWidth (columnSum z R) R=L ∧
    (∀ i,i<L → nextColumns (columnSum z R) R i=columnSum d L i) ∧
    carry (columnSum z R) R=1 ∧
    a<2 ∧
    b<2 ∧
    c<2 ∧
    r<2 ∧
    k<2 ∧
    b≤c ∧
    r≤c ∧
    r≤k ∧
    wordPrefix (columnSum z R) 5=[14,7+9*a,3+9*b,9+9*c,9*r] ∧
    OverflowTail [12,10,12,9] (segment (columnSum z R) 1 4) 14 1 1 ∧
    carry (columnSum z R) 1=1 ∧
    carry (columnSum z R) 2=a ∧
    carry (columnSum z R) 3=b ∧
    carry (columnSum z R) 4=c ∧
    carry (columnSum z R) 5=r ∧
    carry (columnSum z R) (R-1)=a ∧
    carry (columnSum z R) (R-2)=b ∧
    carry (columnSum z R) (R-3)=c ∧
    carry (columnSum z R) (R-4)=r ∧
    carry (columnSum z R) (R-5)=k ∧
    SevenColumn.carry (columnSum z R 4) (carry (columnSum z R) (R-5))=carry (columnSum z R) (R-4) ∧
    SevenColumn.carry (9*r) k=r ∧
    actualState R (columnSum z R) 1=⟨1,1,a,Int.ofNat ((14+a)%10),true⟩ ∧
    actualState R (columnSum z R) 2=⟨1,a,b,Int.ofNat ((7+9*a+b)%10),true⟩ ∧
    actualState R (columnSum z R) 3=⟨1,b,c,Int.ofNat ((3+9*b+c)%10),true⟩ ∧
    actualState R (columnSum z R) 4=⟨1,c,r,Int.ofNat ((9+9*c+r)%10),true⟩ ∧
    actualState R (columnSum z R) 5=⟨1,r,k,Int.ofNat ((9*r+k)%10),true⟩ ∧
    columnSum d L 5=(columnSum z R 5+r)%10+(9*r+k)%10 ∧
    (R=9 → r=0 ∧ k=c) ∧
    a=1 ∧ b=1 ∧ c=1 ∧ r=1 ∧ k=1 ∧
    wordPrefix (columnSum z R) 5=[14,16,12,18,9]
  ) := rfl

#print axioms Direct196Overflow.BFiveTwelveTenTwelveNineSelected.actual_five_twelve_ten_twelve_nine_selected_history
#print axioms Direct196Overflow.BFiveTwelveTenTwelveNineSelected.FiveTwelveTenTwelveNineSelectedAt
