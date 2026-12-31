import P196.Direct196Overflow.COneAOneActualNinePair
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow.COneOnePairedNine
set_option autoImplicit false
example (w : List Nat)
    (member : w ∈ fastPrefixPredecessors [1,7,7,8,14,14,9]) :
    w.getD 0 0=10 ∧ (w.getD 6 0=2 ∨ w.getD 6 0=11) :=
  Direct196Overflow.COneAOneActualNinePair.raw_growing_seventh_shape w member
example (t n : Nat) (d p current : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[1,7,7,8,14,14,9])
    (adP : Admissible n p)
    (zeroR : carry (columnSum d n) n=0)
    (zeroP : carry p n=0)
    (mapR : ∀ j,j<n → nextColumns (columnSum d n) n j=p j)
    (mapP : ∀ j,j<n → nextColumns p n j=current j)
    (cut : OneZeroCut n 7 (columnSum d n) p)
    (nine : columnSum d n 7=9) :
    columnSum d n 8=9 ∧ p 7=9 ∧ p 8=9 ∧
    OneZeroCut n 9 (columnSum d n) p ∧
    ∃ a K, Canonical (orbit 196 (t-1)) a K ∧ K+1=n ∧
      Admissible K (columnSum a K) ∧ carry (columnSum a K) K=1 ∧
      nextWidth (columnSum a K) K=n ∧
      (∀ j,j<n → nextColumns (columnSum a K) K j=columnSum d n j) ∧
      wordPrefix (columnSum a K) 7 ∈ fastPrefixPredecessors [1,7,7,8,14,14,9] ∧
      (columnSum a K 7=7 ∨ columnSum a K 7=16) ∧
      (columnSum a K 8=2 ∨ columnSum a K 8=11) :=
  Direct196Overflow.COneAOneActualNinePair.actual_c1a1_nine_pair t n d p current can head adP zeroR zeroP mapR mapP cut nine
#print axioms Direct196Overflow.COneAOneActualNinePair.raw_growing_seventh_shape
#print axioms Direct196Overflow.COneAOneActualNinePair.actual_c1a1_nine_pair
