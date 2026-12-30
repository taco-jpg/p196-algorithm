import P196.Direct196Overflow.BTenThreeElevenNineReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail)

#check (@Direct196Overflow.BTenThreeElevenNineReturn.previous_ten_three_eleven_nine :
  ∀ (t n : Nat) (d : Nat → Nat),
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[10,3,11,9] →
    Direct196Overflow.BTenThreeElevenNineReturn.TenThreeElevenNineEarlierAt t n d)

#check (@Direct196Overflow.BTenThreeElevenNineReturn.TenThreeElevenNineEarlierAt :
  Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
    Direct196Overflow.BTenThreeElevenNineReturn.TenThreeElevenNineEarlierAt t n d =
  (Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[10,3,11,9] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((R=n ∧ 9≤R ∧ carry (columnSum r R) R=0 ∧
      NoOverflow [10,3,11,9] (wordPrefix (columnSum r R) 4) 0 0 ∧
      wordPrefix (columnSum r R) 4=[5,1,15,14] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1 ∧
      carry (columnSum r R) 4=1 ∧ carry (columnSum r R) (R-4)=0 ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨0,1,1,-1,true⟩ ∧
      actualState R (columnSum r R) 4=⟨0,1,0,-1,true⟩) ∨
     (R+1=n ∧ carry (columnSum r R) R=1 ∧
      OverflowTail [3,11,9] (segment (columnSum r R) 1 3) 9 0 1 ∧
      ∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2 ∧
      wordPrefix (columnSum r R) 4=[9,13,7+9*a,2+9*b] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
      carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=a ∧
      carry (columnSum r R) 3=a ∧ carry (columnSum r R) (R-3)=b ∧
      carry (columnSum r R) 4=b ∧ carry (columnSum r R) (R-4)=f ∧
      SevenColumn.carry (2+9*b) f=b ∧
      actualState R (columnSum r R) 1=⟨1,0,1,0,true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,1,a,Int.ofNat ((13+a)%10),true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,a,b,Int.ofNat ((7+9*a+b)%10),true⟩ ∧
      actualState R (columnSum r R) 4=⟨1,b,f,Int.ofNat ((2+9*b+f)%10),true⟩ ∧
      (R=7 → b=0 ∧ f=a) ∧ (R=8 → f=b)))) := rfl

#print axioms Direct196Overflow.BTenThreeElevenNineReturn.previous_ten_three_eleven_nine
#print axioms Direct196Overflow.BTenThreeElevenNineReturn.TenThreeElevenNineEarlierAt
