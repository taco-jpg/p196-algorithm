import P196.Direct196Overflow.COneAOneG47NextColumn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneG47PairedHistory
open Direct196Overflow.COneAOneG47NextColumn
set_option autoImplicit false
example (j h g r b k : Nat) :
    NextColumnCases j h g r b k ↔
    ((j=10 ∧ h=0 ∧ g=1 ∧ r=3 ∧ b=0 ∧ k=0) ∨
  (j=10 ∧ h=0 ∧ g=2 ∧ r=4 ∧ b=1 ∧ k=0) ∨
  (j=13 ∧ h=3 ∧ g=7 ∧ r=9 ∧ b=0 ∧ k=0) ∨
  (j=14 ∧ h=4 ∧ g=10 ∧ r=3 ∧ b=1 ∧ k=1) ∨
  (j=15 ∧ h=5 ∧ g=11 ∧ r=4 ∧ b=0 ∧ k=1) ∨
  (j=17 ∧ h=7 ∧ g=16 ∧ r=9 ∧ b=1 ∧ k=1)) := Iff.rfl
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
    (G47PairedHistoryAt t n H J d h j ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    (r 9=3 ∨ r 9=4 ∨ r 9=9)) ∧
    NextColumnCases (columnSum j J 9) (columnSum h H 9)
      (columnSum d n 9) (r 9)
      (carry (columnSum h H) (H-10)) (carry (columnSum d n) (n-9)) ∧
    carry (columnSum j J) 10=1 ∧
    carry (columnSum h H) 10=0 ∧
    carry (columnSum d n) 10=carry (columnSum d n) (n-9) :=
  Direct196Overflow.COneAOneG47NextColumn.actual_g47_next_cases t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ adR adP zeroR zeroP mapG mapR mapP cut nine
#print axioms Direct196Overflow.COneAOneG47NextColumn.NextColumnCases
#print axioms Direct196Overflow.COneAOneG47NextColumn.actual_g47_next_cases
