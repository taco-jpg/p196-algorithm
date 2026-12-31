import P196.Direct196Overflow.BEightNineFourNineReturn

namespace Direct196Overflow.BEightNineFourNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (t n : Nat) (d : Nat → Nat) (_room : 5≤n)
      (_can : Canonical (orbit 196 t) d n)
      (_head : wordPrefix (columnSum d n) 4=[8,9,4,9]),
      EightNineFourNineEarlierAt t n d :=
  previous_eight_nine_four_nine

example : Nat → Nat → (Nat → Nat) → Prop := EightNineFourNineEarlierAt

example (t n : Nat) (d : Nat → Nat) :
    EightNineFourNineEarlierAt t n d ↔
    (Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[8,9,4,9] ∧ 8≤n ∧ 4≤t ∧
  ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((carry (columnSum r R) R=0 ∧ R=n ∧ 8≤R ∧
      wordPrefix (columnSum r R) 4=[4,4,12,9] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
      carry (columnSum r R) 4=1 ∧ carry (columnSum r R) (R-4)=0 ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧
      actualState R (columnSum r R) 4=⟨0,1,0,-1,true⟩ ∧
      NoOverflow [8,9,4,9] (wordPrefix (columnSum r R) 4) 0 0) ∨
     (carry (columnSum r R) R=1 ∧ R+1=n ∧
      ∃ a b c f : Nat,a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧
        wordPrefix (columnSum r R) 4=[17,1+9*a,3+9*b,6+9*c] ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
        carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
        carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=c ∧
        carry (columnSum r R) 4=c ∧ carry (columnSum r R) (R-4)=f ∧
        SevenColumn.carry (1+9*a) b=a ∧
        SevenColumn.carry (3+9*b) c=b ∧
        SevenColumn.carry (6+9*c) f=c ∧
        actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (7+a),true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((1+9*a+b)%10),true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,b,c,Int.ofNat ((3+9*b+c)%10),true⟩ ∧
        actualState R (columnSum r R) 4=⟨1,c,f,Int.ofNat ((6+9*c+f)%10),true⟩ ∧
        OverflowTail [9,4,9] (segment (columnSum r R) 1 3) 17 1 1))) := Iff.rfl

#print axioms previous_eight_nine_four_nine
#print axioms EightNineFourNineEarlierAt
end Direct196Overflow.BEightNineFourNineReturn
