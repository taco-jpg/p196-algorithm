import P196.Direct196Overflow.BThirteenNineElevenBoundary

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Direct196Overflow.BThirteenNineElevenBoundary
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open BSixFourteenFifteenReturn (FifteenEightSevenFamilyEarlierAt)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example : ∀ (t n : Nat) (d : Nat → Nat)
    (_history : BThirteenNineElevenReturn.ThirteenNineElevenEarlierAt t n d),
    ThirteenNineElevenBoundaryAt t n d :=
  Direct196Overflow.BThirteenNineElevenBoundary.refine_thirteen_nine_eleven_history

example : ∀ (t n : Nat) (d : Nat → Nat) (_room : 4≤n)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[13,9,11]),
    ThirteenNineElevenBoundaryAt t n d :=
  Direct196Overflow.BThirteenNineElevenBoundary.previous_thirteen_nine_eleven_boundary

#check (Direct196Overflow.BThirteenNineElevenBoundary.ThirteenNineElevenBoundaryAt : Nat → Nat → (Nat → Nat) → Prop)
example (t n : Nat) (d : Nat → Nat) :
    Direct196Overflow.BThirteenNineElevenBoundary.ThirteenNineElevenBoundaryAt t n d = (
Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[13,9,11] ∧ 7≤n ∧ 4≤t ∧ 8≤n ∧ 11≤t ∧
  ∃ (r : Nat → Nat) (R l c : Nat),
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 7≤R ∧ 3≤t-1 ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    NoOverflow [13,9,11,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    wordPrefix (columnSum r R) 3=[6,14,15] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧
    l<2 ∧ c<2 ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) 1 ∧
    SevenColumn.carry (columnSum r R 3) c=0 ∧
    columnSum d n 3=(columnSum r R 3+1)%10+(columnSum r R 3+c)%10 ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩
    ) ∧ BSixFourteenFifteenBoundary.SixFourteenFifteenBoundaryAt (t-1) R r
    ) := rfl

#print axioms Direct196Overflow.BThirteenNineElevenBoundary.refine_thirteen_nine_eleven_history
#print axioms Direct196Overflow.BThirteenNineElevenBoundary.previous_thirteen_nine_eleven_boundary
#print axioms Direct196Overflow.BThirteenNineElevenBoundary.ThirteenNineElevenBoundaryAt
