import P196.Direct196Overflow.COneAOneG47TwoParents
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneG47ThreeParents
open Direct196Overflow.COneAOneG47TwoParents
set_option autoImplicit false

example : TwoJHeads = [[14,2,8,18,8,18,6],[14,2,8,18,8,18,15]] := rfl
#print axioms Direct196Overflow.COneAOneG47TwoParents.TwoJHeads

example (t n H J : Nat) (d h j : Nat → Nat) :
    G47TwoParentHistoryAt t n H J d h j =
    (G47ThreeParentHistoryAt t n H J d h j ∧
  wordPrefix (columnSum j J) 7 ∈ TwoJHeads) := rfl
#print axioms Direct196Overflow.COneAOneG47TwoParents.G47TwoParentHistoryAt

example (t n H J : Nat) (d h j : Nat → Nat)
    (history : G47ThreeParentHistoryAt t n H J d h j) :
    G47TwoParentHistoryAt t n H J d h j :=
  Direct196Overflow.COneAOneG47TwoParents.actual_g47_two_parents
    t n H J d h j history
#print axioms Direct196Overflow.COneAOneG47TwoParents.actual_g47_two_parents

example (t n H J : Nat) (d h j r p current : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,11])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (adR : Admissible (n+1) r) (adP : Admissible (n+1) p)
    (zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)
    (mapG : ∀ k,k<n+1 → nextColumns (columnSum d n) n k=r k)
    (mapR : ∀ k,k<n+1 → nextColumns r (n+1) k=p k)
    (mapP : ∀ k,k<n+1 → nextColumns p (n+1) k=current k)
    (cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9) :
    G47TwoParentHistoryAt t n H J d h j ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    (r 9=3 ∨ r 9=4 ∨ r 9=9) :=
  Direct196Overflow.COneAOneG47TwoParents.actual_g47_paired_two_parents
    t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ adR adP zeroR zeroP mapG mapR mapP cut nine
#print axioms Direct196Overflow.COneAOneG47TwoParents.actual_g47_paired_two_parents
