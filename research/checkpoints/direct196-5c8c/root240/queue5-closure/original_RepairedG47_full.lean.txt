import P196.Direct196Overflow.COneAOneG47PairedHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneG47PairedHistory
set_option autoImplicit false

example (t n H J : Nat) (d h j : Nat → Nat) :
    G47PairedHistoryAt t n H J d h j =
    (Canonical (orbit 196 t) d n ∧
  Canonical (orbit 196 (t-1)) h H ∧
  Canonical (orbit 196 (t-2)) j J ∧
  nextWidth (columnSum h H) H=n ∧ nextWidth (columnSum j J) J=H ∧
  (∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k) ∧
  (∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k) ∧
  wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,11] ∧
  13≤n ∧ 19≤t ∧
  wordPrefix (columnSum h H) 7=[5,7,10,17,17,17,15] ∧
  carry (columnSum h H) H=0 ∧ H=n ∧
  carry (columnSum j J) J=1 ∧ J+1=H ∧
  columnSum j J 0=14 ∧
  ((columnSum j J 6=6 ∧ carry (columnSum j J) 7=0) ∨
   (columnSum j J 6=15 ∧ carry (columnSum j J) 7=1)) ∧
  columnSum j J 7=1 ∧ columnSum j J 8=9 ∧
  columnSum h H 7=7 ∧ columnSum h H 8=11 ∧
  columnSum d n 7=16 ∧ columnSum d n 8=2 ∧
  carry (columnSum h H) 7=1 ∧ carry (columnSum h H) (H-7)=0 ∧
  carry (columnSum h H) 8=0 ∧ carry (columnSum h H) (H-8)=1 ∧
  carry (columnSum h H) 9=1 ∧ carry (columnSum h H) (H-9)=0 ∧
  carry (columnSum j J) 8=0 ∧ carry (columnSum j J) (J-7)=0 ∧
  carry (columnSum j J) (J-8)=1 ∧
  carry (columnSum j J) 9=0 ∧ carry (columnSum j J) (J-9)=1 ∧
  carry (columnSum d n) 7=1 ∧ carry (columnSum d n) 8=1 ∧
  carry (columnSum d n) 9=0 ∧ carry (columnSum d n) (n-7)=1 ∧
  carry (columnSum d n) (n-8)=0) := rfl
#print axioms Direct196Overflow.COneAOneG47PairedHistory.G47PairedHistoryAt

example (t n H J : Nat) (d h j : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,11])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (g7 : columnSum d n 7=16)
    (g8 : columnSum d n 8=2 ∨ columnSum d n 8=11) :
    G47PairedHistoryAt t n H J d h j :=
  Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_history
    t n H J d h j canG canH canJ headG nextH nextJ mapH mapJ g7 g8
#print axioms Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_history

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
    G47PairedHistoryAt t n H J d h j ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    (r 9=3 ∨ r 9=4 ∨ r 9=9) :=
  Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_successor
    t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ
    adR adP zeroR zeroP mapG mapR mapP cut nine
#print axioms Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_successor
