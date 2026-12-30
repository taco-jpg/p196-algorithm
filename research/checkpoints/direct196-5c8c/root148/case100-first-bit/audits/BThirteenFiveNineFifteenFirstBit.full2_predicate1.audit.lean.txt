import P196.Direct196Overflow.BThirteenFiveNineFifteenFirstBit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail)
open DecimalPrefixCylinderAncestry DecimalTerminalNineGrowingCylinders
set_option autoImplicit false

example (t J : Nat) (e : Nat → Nat)
    (late : 14≤t) (can : Canonical (orbit 196 t) e J) :
    cols (columnSum e J) 0 6 ∉ [[12,3,13,9,3,6],[12,3,13,9,3,7],[12,3,13,9,3,8],[12,3,13,9,3,9],[12,3,13,9,3,15],[12,3,13,9,3,16],[12,3,13,9,3,17],[12,3,13,9,3,18]] :=
  _root_.Direct196Overflow.BThirteenFiveNineFifteenFirstBit.actual196_no_low_one_sixth_late t J e late can

example (t n u : Nat) (d : Nat → Nat) (room : 6≤n) (ubit : u<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 5=[13,5,9,15,5+9*u]) :
    _root_.Direct196Overflow.BThirteenFiveNineFifteenFirstBit.ThirteenFiveNineFifteenFirstBitAt t n u d :=
  _root_.Direct196Overflow.BThirteenFiveNineFifteenFirstBit.previous_thirteen_five_nine_fifteen_first_bit
    t n u d room ubit can head

example (t n u : Nat) (d : Nat → Nat) :
    _root_.Direct196Overflow.BThirteenFiveNineFifteenFirstBit.ThirteenFiveNineFifteenFirstBitAt t n u d =
  (
Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 5=[13,5,9,15,5+9*u] ∧
  u<2 ∧ 12≤n ∧ 6≤t ∧
  ∃ (y : Nat → Nat) (K : Nat) (z : Nat → Nat) (R : Nat)
      (w : Nat → Nat) (W a k : Nat),
    a<2 ∧
    k<2 ∧
    11≤W ∧
    12≤K ∧
    12≤R ∧
    Canonical (orbit 196 (t-1)) y K ∧
    Admissible K (columnSum y K) ∧
    K=n ∧
    5≤t-1 ∧
    nextWidth (columnSum y K) K=n ∧
    (∀ i,i<n → nextColumns (columnSum y K) K i=columnSum d n i) ∧
    carry (columnSum y K) K=0 ∧
    wordPrefix (columnSum y K) 5=[6,12,14,7,2+5*u] ∧
    NoOverflow [13,5,9,15,5+9*u] (wordPrefix (columnSum y K) 5) 0 0 ∧
    carry (columnSum y K) 1=0 ∧
    carry (columnSum y K) (K-1)=1 ∧
    carry (columnSum y K) 2=1 ∧
    carry (columnSum y K) (K-2)=1 ∧
    carry (columnSum y K) 3=1 ∧
    carry (columnSum y K) (K-3)=0 ∧
    carry (columnSum y K) 4=0 ∧
    carry (columnSum y K) (K-4)=0 ∧
    carry (columnSum y K) 5=0 ∧
    carry (columnSum y K) (K-5)=1-u ∧
    actualState K (columnSum y K) 1=⟨0,0,1,-1,true⟩ ∧
    actualState K (columnSum y K) 2=⟨0,1,1,-1,true⟩ ∧
    actualState K (columnSum y K) 3=⟨0,1,0,-1,true⟩ ∧
    actualState K (columnSum y K) 4=⟨0,0,0,-1,true⟩ ∧
    actualState K (columnSum y K) 5=⟨0,0,1-u,-1,true⟩ ∧
    SevenColumn.carry (2+5*u) (1-u)=0 ∧
    Canonical (orbit 196 (t-2)) z R ∧
    Admissible R (columnSum z R) ∧
    R=K ∧
    4≤t-2 ∧
    nextWidth (columnSum z R) R=K ∧
    (∀ i,i<K → nextColumns (columnSum z R) R i=columnSum y K i) ∧
    carry (columnSum z R) R=0 ∧
    wordPrefix (columnSum z R) 5=[3,6,7,3,11+2*u] ∧
    NoOverflow [6,12,14,7,2+5*u] (wordPrefix (columnSum z R) 5) 0 0 ∧
    carry (columnSum z R) 1=0 ∧
    carry (columnSum z R) (R-1)=0 ∧
    carry (columnSum z R) 2=0 ∧
    carry (columnSum z R) (R-2)=0 ∧
    carry (columnSum z R) 3=0 ∧
    carry (columnSum z R) (R-3)=0 ∧
    carry (columnSum z R) 4=0 ∧
    carry (columnSum z R) (R-4)=1 ∧
    carry (columnSum z R) 5=1 ∧
    carry (columnSum z R) (R-5)=u ∧
    actualState R (columnSum z R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum z R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum z R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum z R) 4=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum z R) 5=⟨0,1,u,-1,true⟩ ∧
    SevenColumn.carry (11+2*u) u=1 ∧
    Canonical (orbit 196 (t-3)) w W ∧
    Admissible W (columnSum w W) ∧
    W+1=R ∧
    3≤t-3 ∧
    nextWidth (columnSum w W) W=R ∧
    (∀ i,i<R → nextColumns (columnSum w W) W i=columnSum z R i) ∧
    carry (columnSum w W) W=1 ∧
    wordPrefix (columnSum w W) 5=[12,3+9*a,13,9,1+2*u] ∧
    OverflowTail [6,7,3,11+2*u] (segment (columnSum w W) 1 4) 12 1 1 ∧
    carry (columnSum w W) 1=1 ∧
    carry (columnSum w W) (W-1)=a ∧
    carry (columnSum w W) 2=a ∧
    carry (columnSum w W) (W-2)=1 ∧
    carry (columnSum w W) 3=1 ∧
    carry (columnSum w W) (W-3)=0 ∧
    carry (columnSum w W) 4=1 ∧
    carry (columnSum w W) (W-4)=0 ∧
    carry (columnSum w W) 5=0 ∧
    carry (columnSum w W) (W-5)=k ∧
    actualState W (columnSum w W) 1=⟨1,1,a,Int.ofNat (2+a),true⟩ ∧
    actualState W (columnSum w W) 2=⟨1,a,1,Int.ofNat (4-a),true⟩ ∧
    actualState W (columnSum w W) 3=⟨1,1,0,Int.ofNat (3),true⟩ ∧
    actualState W (columnSum w W) 4=⟨1,1,0,Int.ofNat (9),true⟩ ∧
    actualState W (columnSum w W) 5=⟨1,0,k,Int.ofNat (1+2*u+k),true⟩ ∧
    SevenColumn.carry (1+2*u) k=0 ∧
    columnSum z R 5=(columnSum w W 5)%10+(1+2*u+k) ∧
    columnSum y K 5=(columnSum z R 5+1)%10+(columnSum z R 5+carry (columnSum z R) (R-6))%10 ∧
    columnSum d n 5=(columnSum y K 5)%10+(columnSum y K 5+carry (columnSum y K) (K-6))%10 ∧
    SevenColumn.carry (columnSum w W 5) (carry (columnSum w W) (W-6))=k ∧
    SevenColumn.carry (columnSum z R 5) (carry (columnSum z R) (R-6))=u ∧
    SevenColumn.carry (columnSum y K 5) (carry (columnSum y K) (K-6))=1-u ∧
    (u=1 → a=1)
  ) := rfl

#print axioms Direct196Overflow.BThirteenFiveNineFifteenFirstBit.actual196_no_low_one_sixth_late
#print axioms Direct196Overflow.BThirteenFiveNineFifteenFirstBit.previous_thirteen_five_nine_fifteen_first_bit
