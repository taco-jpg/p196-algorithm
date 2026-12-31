import P196.Direct196Overflow.BThirteenNineElevenFourthSelected

namespace Direct196Overflow.BThirteenNineElevenFourthSelectedAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
open BSixFourteenFifteenReturn
open BSixFourteenFifteenFourthSelected
open BThirteenNineElevenBoundary
open Direct196Overflow.BThirteenNineElevenFourthSelected
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example : ∀ (t n : Nat) (d : Nat → Nat)
    (_history : ThirteenNineElevenBoundaryAt t n d),
    ThirteenNineElevenFourthSelectedAt t n d :=
  Direct196Overflow.BThirteenNineElevenFourthSelected.refine_thirteen_nine_eleven_fourth_selected

example : ∀ (t n : Nat) (d : Nat → Nat) (_room : 4≤n)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 3=[13,9,11]),
    ThirteenNineElevenFourthSelectedAt t n d :=
  Direct196Overflow.BThirteenNineElevenFourthSelected.previous_thirteen_nine_eleven_fourth_selected

#check (Direct196Overflow.BThirteenNineElevenFourthSelected.ThirteenNineElevenFourthSelectedAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
  Direct196Overflow.BThirteenNineElevenFourthSelected.ThirteenNineElevenFourthSelectedAt t n d =
  (Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[13,9,11] ∧ 7≤n ∧ 4≤t ∧ 8≤n ∧ 11≤t ∧
  ∃ (r : Nat → Nat) (R l c : Nat),
    (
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
    ) ∧
    SixFourteenFifteenFourthSelectedAt (t-1) R r ∧
    (l=1 → columnSum r R 3=9 ∧ c=0 ∧ columnSum d n 3=9 ∧ 9≤n)) := rfl

#print axioms Direct196Overflow.BThirteenNineElevenFourthSelected.refine_thirteen_nine_eleven_fourth_selected
#print axioms Direct196Overflow.BThirteenNineElevenFourthSelected.previous_thirteen_nine_eleven_fourth_selected
#print axioms Direct196Overflow.BThirteenNineElevenFourthSelected.ThirteenNineElevenFourthSelectedAt
end Direct196Overflow.BThirteenNineElevenFourthSelectedAudit
