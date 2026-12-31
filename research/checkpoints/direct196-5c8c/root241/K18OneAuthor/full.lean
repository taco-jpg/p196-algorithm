import P196.Direct196Overflow.COneAOneG47FirstKOne
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneG47PairedHistory
open Direct196Overflow.COneAOneG47NextColumn
open Direct196Overflow.COneAOneG47FirstKNext
open Direct196Overflow.COneAOneG47FirstKEighteen
open Direct196Overflow.COneAOneG47FirstKOne
set_option autoImplicit false

example (g r : Nat → Nat) (n start : Nat)
    (adG : Admissible n g) (adR : Admissible (n+1) r)
    (growing : carry g n=1)
    (mapG : ∀ j,j<n+1 → nextColumns g n j=r j)
    (positive : 0<start) (room : start≤n)
    (previous : g (start-1)=9) (low : carry g start=1)
    (far : carry g (n-start)=0)
    (targetFar : carry r (n+1-start)=0) : False :=
  Direct196Overflow.COneAOneG47FirstKOne.growing_upper_nine_state_impossible g r n start adG adR growing mapG positive room previous low far targetFar

example (n i : Nat) (g r p current : Nat → Nat) :
    Direct196Overflow.COneAOneG47FirstKOne.OneExitAt n i g r p current =
    (g (i-1)=11 ∧ g i=9 ∧ carry g i=1 ∧ carry g (n-i)=0 ∧
  carry g (i+1)=1 ∧ carry g (n-(i+1))=0 ∧
  carry r ((n+1)-(i+1))=1 ∧ p i=4 ∧
  carry r (i+1)=0 ∧ carry p (i+1)=0 ∧
  current i=9+carry p ((n+1)-(i+1)) ∧
  (current i=9 ∨ current i=10)) := by rfl

example (n i : Nat) (g r p current : Nat → Nat)
    (positive : 0<i) (inside : i<n)
    (adG : Admissible n g)
    (adR : Admissible (n+1) r) (adP : Admissible (n+1) p)
    (growing : carry g n=1)
    (zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)
    (mapG : ∀ j,j<n+1 → nextColumns g n j=r j)
    (mapR : ∀ j,j<n+1 → nextColumns r (n+1) j=p j)
    (mapP : ∀ j,j<n+1 → nextColumns p (n+1) j=current j)
    (cut : OneZeroCut (n+1) i r p)
    (previous : g (i-1)=2 ∨ g (i-1)=11)
    (one : r i=1) :
    OneExitAt n i g r p current :=
  Direct196Overflow.COneAOneG47FirstKOne.growing_paired_one_exit n i g r p current positive inside adG adR adP growing zeroR zeroP mapG mapR mapP cut previous one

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
    (cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9)
    (K : Nat) (k : Nat → Nat)
    (canK : Canonical (orbit 196 (t-3)) k K)
    (headK : wordPrefix (columnSum k K) 7=[7,1,4,9,4,9,3])
    (nextK : nextWidth (columnSum k K) K=J)
    (mapK : ∀ i,i<J → nextColumns (columnSum k K) K i=columnSum j J i) :
    ((((G47PairedHistoryAt t n H J d h j ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    (r 9=3 ∨ r 9=4 ∨ r 9=9)) ∧
    NextColumnCases (columnSum j J 9) (columnSum h H 9)
      (columnSum d n 9) (r 9)
      (carry (columnSum h H) (H-10)) (carry (columnSum d n) (n-9)) ∧
    carry (columnSum j J) 10=1 ∧
    carry (columnSum h H) 10=0 ∧
    carry (columnSum d n) 10=carry (columnSum d n) (n-9)) ∧
    (columnSum k K 7=0 ∧ columnSum k K 8=9 ∧
    carry (columnSum k K) 7=0 ∧ carry (columnSum k K) (K-7)=0 ∧
    carry (columnSum k K) 8=0 ∧ carry (columnSum k K) (K-8)=1 ∧
    carry (columnSum k K) 9=0 ∧ carry (columnSum k K) (K-9)=1) ∧
    FirstKNextCases (columnSum k K 9) (columnSum j J 9)
      (columnSum h H 9) (columnSum d n 9) (r 9)
      (carry (columnSum k K) (K-10)) (carry (columnSum h H) (H-10))
      (carry (columnSum d n) (n-9)) ∧
    carry (columnSum k K) 10=1 ∧
    carry (columnSum d n) (n-9)=1 ∧ carry (columnSum d n) 10=1) ∧
    columnSum k K 9=18 ∧ columnSum j J 9=17 ∧
    columnSum h H 9=7 ∧ columnSum d n 9=16 ∧ r 9=9 ∧
    r 10=9 ∧ p 9=9 ∧ p 10=9 ∧ OneZeroCut (n+1) 11 r p ∧
    (1≤r 11 ∧ (r 11≤4 ∨ r 11=9)) ∧
    13≤K ∧ 19≤t-3 ∧
    ∃ (l m : Nat → Nat) (L M : Nat),
      Canonical (orbit 196 (t-4)) l L ∧
      Canonical (orbit 196 (t-5)) m M ∧
      nextWidth (columnSum l L) L=K ∧
      nextWidth (columnSum m M) M=L ∧
      (∀ i,i<K → nextColumns (columnSum l L) L i=columnSum k K i) ∧
      (∀ i,i<L → nextColumns (columnSum m M) M i=columnSum l L i) ∧
      L=K ∧ M+1=L ∧
      wordPrefix (columnSum l L) 7=[3,10,11,14,1,9,11] ∧
      wordPrefix (columnSum m M) 7 ∈ fastPrefixPredecessors [3,10,11,14,1,9,11] ∧
      columnSum m M 0=12 ∧ (columnSum m M 6=4 ∨ columnSum m M 6=13) ∧
      carry (columnSum l L) L=0 ∧ carry (columnSum m M) M=1 ∧
      columnSum l L 7=9 ∧ columnSum l L 8=14 ∧ columnSum l L 9=8 ∧
      carry (columnSum l L) 9=1 ∧ carry (columnSum l L) (L-9)=0 ∧
      ((columnSum m M 7=5 ∧ carry (columnSum m M) 8=0) ∨
       (columnSum m M 7=14 ∧ carry (columnSum m M) 8=1)) ∧
      columnSum m M 8=18 ∧ columnSum m M 9=9 ∧
      carry (columnSum m M) (M-8)=1 ∧
      carry (columnSum m M) (M-9)=0 ∧ carry (columnSum m M) (M-10)=0 ∧
      carry (columnSum m M) 9=1 ∧ carry (columnSum m M) 10=1 ∧
      carry (columnSum l L) (L-10)=1 ∧ carry (columnSum l L) 10=0 ∧
      EighteenNextCases (columnSum m M 10) (columnSum l L 10)
        (columnSum k K 10) (columnSum j J 10) (columnSum h H 10)
        (columnSum d n 10) (carry (columnSum k K) (K-11))
        (carry (columnSum j J) (J-10)) (carry (columnSum h H) (H-11))
        (carry (columnSum d n) (n-10)) ∧
      carry (columnSum l L) (L-11)=1 ∧
      carry (columnSum m M) 11=0 ∧ carry (columnSum l L) 11=1 ∧
      carry (columnSum k K) 11=1 ∧ carry (columnSum h H) 11=1 ∧
      carry (columnSum j J) 11=carry (columnSum j J) (J-10) ∧
      carry (columnSum d n) 11=carry (columnSum d n) (n-10)) ∧
    (r 11=1 → OneExitAt n 11 (columnSum d n) r p current) :=
  Direct196Overflow.COneAOneG47FirstKOne.actual_first_k_eighteen_one_exit t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ adR adP zeroR zeroP mapG mapR mapP cut nine K k canK headK nextK mapK

#print axioms Direct196Overflow.COneAOneG47FirstKOne.growing_upper_nine_state_impossible
#print axioms Direct196Overflow.COneAOneG47FirstKOne.OneExitAt
#print axioms Direct196Overflow.COneAOneG47FirstKOne.growing_paired_one_exit
#print axioms Direct196Overflow.COneAOneG47FirstKOne.actual_first_k_eighteen_one_exit
