import P196.Direct196Overflow.BSixTenFiveFourthReturn

namespace Direct196Overflow.BSixTenFiveFourthReturnAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open BThirteenZeroElevenReturn
open Actual196FourteenSourceNineReturnSlice (prefix_four)
open Direct196Overflow.BSixTenFiveFourthReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example : ∀ (t n : Nat) (d : Nat → Nat) (_history : SixTenFiveEarlierAt t n d),
    SixTenFiveFourthAt t n d :=
  Direct196Overflow.BSixTenFiveFourthReturn.refine_six_ten_five_fourth

example : ∀ (t n : Nat) (d : Nat → Nat) (_room : 4≤n)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[6,10,5]),
    SixTenFiveFourthAt t n d :=
  Direct196Overflow.BSixTenFiveFourthReturn.previous_six_ten_five_fourth

example : ∀ (t n : Nat) (d : Nat → Nat) (_history : ThirteenZeroElevenEarlierAt t n d),
    ThirteenZeroElevenFourthAt t n d :=
  Direct196Overflow.BSixTenFiveFourthReturn.refine_thirteen_zero_eleven_fourth

example : ∀ (t n : Nat) (d : Nat → Nat) (_room : 4≤n)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[13,0,11]),
    ThirteenZeroElevenFourthAt t n d :=
  Direct196Overflow.BSixTenFiveFourthReturn.previous_thirteen_zero_eleven_fourth

#check (Direct196Overflow.BSixTenFiveFourthReturn.SixTenFiveFourthAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
  Direct196Overflow.BSixTenFiveFourthReturn.SixTenFiveFourthAt t n d =
  (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,10,5] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((carry (columnSum r R) R=0 ∧ R=n ∧ 7≤R ∧
      wordPrefix (columnSum r R) 3=[3,5,2] ∧
      ∃ l c : Nat,l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
        carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        l=SevenColumn.carry (columnSum r R 3) 0 ∧
        SevenColumn.carry (columnSum r R 3) c=1 ∧
        columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
        actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
        NoOverflow [6,10,5,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0) ∨
     (carry (columnSum r R) R=1 ∧ R+1=n ∧
      ∃ a b f l c : Nat,a<2 ∧ b<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
        wordPrefix (columnSum r R) 3=[15,4+9*a,1+9*b] ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
        carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
        carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=f ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        SevenColumn.carry (1+9*b) f=b ∧
        l=SevenColumn.carry (columnSum r R 3) b ∧
        SevenColumn.carry (columnSum r R 3) c=f ∧
        columnSum d n 3=(columnSum r R 3+b)%10+(1+9*b+f)%10 ∧
        actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat ((15+a)%10),true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((4+9*a+b)%10),true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,b,f,Int.ofNat ((1+9*b+f)%10),true⟩ ∧
        actualState R (columnSum r R) 4=
          ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
        (R=5 → b=1 ∧ f=a ∧ columnSum r R 3=4+9*a) ∧
        OverflowTail [10,5,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1))
    ) ∧ (carry (columnSum r R) R=0 →
      (((columnSum r R 3=9 ∧ carry (columnSum r R) 4=0 ∧
          carry (columnSum r R) (R-4)=1 ∧ columnSum d n 3=9) ∨
        (columnSum r R 3=10 ∧ carry (columnSum r R) 4=1 ∧
          columnSum d n 3=carry (columnSum r R) (R-4))) ∧
       (columnSum d n 3=0 ∨ columnSum d n 3=1 ∨ columnSum d n 3=9)))) := rfl

#check (Direct196Overflow.BSixTenFiveFourthReturn.ThirteenZeroElevenFourthAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
  Direct196Overflow.BSixTenFiveFourthReturn.ThirteenZeroElevenFourthAt t n d =
  (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[13,0,11] ∧
  6≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R c : Nat),
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    6≤R ∧ 4≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[6,10,5] ∧ c<2 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=c ∧
    SevenColumn.carry (columnSum r R 3) c=0 ∧ columnSum r R 3+c≤9 ∧
    columnSum d n 3=2*(columnSum r R 3)+c ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,c,-1,true⟩ ∧
    NoOverflow [13,0,11,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    SixTenFiveEarlierAt (t-1) R r
    ) ∧ SixTenFiveFourthAt (t-1) R r) := rfl

#print axioms Direct196Overflow.BSixTenFiveFourthReturn.refine_six_ten_five_fourth
#print axioms Direct196Overflow.BSixTenFiveFourthReturn.previous_six_ten_five_fourth
#print axioms Direct196Overflow.BSixTenFiveFourthReturn.refine_thirteen_zero_eleven_fourth
#print axioms Direct196Overflow.BSixTenFiveFourthReturn.previous_thirteen_zero_eleven_fourth
#print axioms Direct196Overflow.BSixTenFiveFourthReturn.SixTenFiveFourthAt
#print axioms Direct196Overflow.BSixTenFiveFourthReturn.ThirteenZeroElevenFourthAt
end Direct196Overflow.BSixTenFiveFourthReturnAudit
