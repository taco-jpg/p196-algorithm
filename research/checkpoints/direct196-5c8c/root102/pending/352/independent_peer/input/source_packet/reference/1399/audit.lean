import P196.Direct196Overflow.BThirteenNineNineReturn

/-! Complete full1 theorem type, predicate signature and literal predicate-body
audit. This audit is uncompiled. No source-only dependency is marked accepted. -/
namespace Direct196Overflow.BThirteenNineNineReturnAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
open Direct196Overflow.BThirteenNineNineReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,9,9]) :
    ThirteenNineNineEarlierAt t n d :=
  previous_thirteen_nine_nine t n d room can head

#check (ThirteenNineNineEarlierAt : Nat → Nat → (Nat → Nat) → Prop)

example (t n : Nat) (d : Nat → Nat) :
  ThirteenNineNineEarlierAt t n d =
  (Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[13,9,9] ∧ 7≤n ∧ 4≤t ∧
  ∃ (r : Nat → Nat) (R a l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 7≤R ∧ 3≤t-1 ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    NoOverflow [13,9,9,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    a<2 ∧ wordPrefix (columnSum r R) 3=[6,9+5*a,9+5*a] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=a ∧ carry (columnSum r R) (R-3)=1-a ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,a,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,a,1-a,-1,true⟩ ∧
    l<2 ∧ c<2 ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) a ∧
    SevenColumn.carry (columnSum r R 3) c=1-a ∧
    columnSum d n 3=SevenColumn.lowDigit (columnSum r R 3) a+
      SevenColumn.lowDigit (columnSum r R 3) c ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩) := rfl

#print axioms Direct196Overflow.BThirteenNineNineReturn.previous_thirteen_nine_nine
#print axioms Direct196Overflow.BThirteenNineNineReturn.ThirteenNineNineEarlierAt

end Direct196Overflow.BThirteenNineNineReturnAudit
