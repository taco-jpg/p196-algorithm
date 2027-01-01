import P196.Direct196Overflow.COneAOneG42NextColumn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneG42NextColumn
set_option autoImplicit false

example (j8 g8 j9 h9 g9 r9 jFar9 hFar10 gFar9 : Nat) :
    Direct196Overflow.COneAOneG42NextColumn.G42NextCases j8 g8 j9 h9 g9 r9 jFar9 hFar10 gFar9 ↔
    ((j8=1 ∧ g8=2 ∧ j9=2 ∧ h9=3 ∧ g9=7 ∧ r9=9 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=1 ∧ g8=2 ∧ j9=3 ∧ h9=4 ∧ g9=10 ∧ r9=3 ∧ jFar9=0 ∧ hFar10=1 ∧ gFar9=1) ∨
  (j8=1 ∧ g8=2 ∧ j9=4 ∧ h9=5 ∧ g9=11 ∧ r9=4 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=1) ∨
  (j8=1 ∧ g8=2 ∧ j9=6 ∧ h9=7 ∧ g9=16 ∧ r9=9 ∧ jFar9=0 ∧ hFar10=1 ∧ gFar9=1) ∨
  (j8=1 ∧ g8=2 ∧ j9=11 ∧ h9=3 ∧ g9=7 ∧ r9=9 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=1 ∧ g8=2 ∧ j9=12 ∧ h9=4 ∧ g9=10 ∧ r9=3 ∧ jFar9=1 ∧ hFar10=1 ∧ gFar9=1) ∨
  (j8=1 ∧ g8=2 ∧ j9=13 ∧ h9=5 ∧ g9=11 ∧ r9=4 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=1) ∨
  (j8=1 ∧ g8=2 ∧ j9=15 ∧ h9=7 ∧ g9=16 ∧ r9=9 ∧ jFar9=1 ∧ hFar10=1 ∧ gFar9=1) ∨
  (j8=5 ∧ g8=11 ∧ j9=4 ∧ h9=9 ∧ g9=0 ∧ r9=2 ∧ jFar9=0 ∧ hFar10=1 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=5 ∧ h9=10 ∧ g9=1 ∧ r9=3 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=5 ∧ h9=10 ∧ g9=2 ∧ r9=4 ∧ jFar9=0 ∧ hFar10=1 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=8 ∧ h9=13 ∧ g9=7 ∧ r9=9 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=9 ∧ h9=14 ∧ g9=9 ∧ r9=1 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=9 ∧ h9=14 ∧ g9=9 ∧ r9=2 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=1) ∨
  (j8=5 ∧ g8=11 ∧ j9=9 ∧ h9=14 ∧ g9=10 ∧ r9=3 ∧ jFar9=0 ∧ hFar10=1 ∧ gFar9=1) ∨
  (j8=5 ∧ g8=11 ∧ j9=9 ∧ h9=15 ∧ g9=11 ∧ r9=4 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=1) ∨
  (j8=5 ∧ g8=11 ∧ j9=13 ∧ h9=9 ∧ g9=0 ∧ r9=2 ∧ jFar9=1 ∧ hFar10=1 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=14 ∧ h9=10 ∧ g9=1 ∧ r9=3 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=14 ∧ h9=10 ∧ g9=2 ∧ r9=4 ∧ jFar9=1 ∧ hFar10=1 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=17 ∧ h9=13 ∧ g9=7 ∧ r9=9 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=18 ∧ h9=14 ∧ g9=9 ∧ r9=1 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=18 ∧ h9=14 ∧ g9=9 ∧ r9=2 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=1) ∨
  (j8=5 ∧ g8=11 ∧ j9=18 ∧ h9=14 ∧ g9=10 ∧ r9=3 ∧ jFar9=1 ∧ hFar10=1 ∧ gFar9=1)) := Iff.rfl
#print axioms Direct196Overflow.COneAOneG42NextColumn.G42NextCases

example (t n H J : Nat) (d h j r p current : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,7,16,2])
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
    (13≤n ∧ 19≤t ∧
    wordPrefix (columnSum h H) 7=[5,7,10,17,13,7,11] ∧
    carry (columnSum h H) H=0 ∧ H=n ∧
    carry (columnSum j J) J=1 ∧ J+1=H ∧
    columnSum j J 0=14 ∧ columnSum j J 6=17 ∧
    columnSum j J 7=9 ∧ columnSum h H 7=7 ∧
    carry (columnSum h H) 7=1 ∧ carry (columnSum h H) (H-7)=0 ∧
    carry (columnSum h H) 8=0 ∧ carry (columnSum h H) (H-8)=1 ∧
    carry (columnSum j J) 7=1 ∧ carry (columnSum j J) (J-7)=0 ∧
    carry (columnSum j J) 8=1 ∧ carry (columnSum j J) (J-8)=0 ∧
    ((columnSum j J 8=1 ∧ columnSum h H 8=11 ∧
      columnSum d n 8=2 ∧ carry (columnSum h H) (H-9)=0) ∨
     (columnSum j J 8=5 ∧ columnSum h H 8=15 ∧
      columnSum d n 8=11 ∧ carry (columnSum h H) (H-9)=1)) ∧
    carry (columnSum j J) 9=0 ∧ carry (columnSum h H) 9=1) ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    1≤r 9 ∧ (columnSum d n 8=2 → 3≤r 9) ∧
    G42NextCases (columnSum j J 8) (columnSum d n 8)
      (columnSum j J 9) (columnSum h H 9) (columnSum d n 9) (r 9)
      (carry (columnSum j J) (J-9)) (carry (columnSum h H) (H-10))
      (carry (columnSum d n) (n-9)) :=
  Direct196Overflow.COneAOneG42NextColumn.actual_g42_next_cases t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ adR adP zeroR zeroP mapG mapR mapP cut nine
#print axioms Direct196Overflow.COneAOneG42NextColumn.actual_g42_next_cases
