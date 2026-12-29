import P196.Direct196Overflow.BThirteenNineElevenReturn

/-! Complete full1 type, anonymous predicate signature, literal expanded
predicate-body equality and both axiom audits. Uncompiled candidate audit. -/
namespace Direct196Overflow.BThirteenNineElevenReturnAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
open Direct196Overflow.BThirteenNineElevenReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,9,11]) :
    ThirteenNineElevenEarlierAt t n d :=
  previous_thirteen_nine_eleven t n d room can head

#check (ThirteenNineElevenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
  ThirteenNineElevenEarlierAt t n d =
  (Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[13,9,11] ∧ 7≤n ∧ 4≤t ∧
  ∃ (r : Nat → Nat) (R l c : Nat),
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
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩) := rfl

#print axioms Direct196Overflow.BThirteenNineElevenReturn.previous_thirteen_nine_eleven
#print axioms Direct196Overflow.BThirteenNineElevenReturn.ThirteenNineElevenEarlierAt

end Direct196Overflow.BThirteenNineElevenReturnAudit
