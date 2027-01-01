import P196.Direct196Overflow.COneAOneG42KStepHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG42ThreeGrandparents
open Direct196Overflow.COneAOneG42KStepHistory
set_option autoImplicit false
example (K : Nat) (qK qJ : Nat → Nat) :
    KStepState K qK qJ ↔
    (carry qK K=0 ∧ carry qK 6=0 ∧ carry qK (K-7)=1 ∧
  ((qK 6=8 ∧ qK 7=9 ∧ carry qK 7=0 ∧ carry qK (K-8)=1 ∧
    carry qK 8=0 ∧ carry qK (K-9)=1 ∧ carry qK 9=1 ∧
    ((qK 8=10 ∧ qJ 8=1) ∨ (qK 8=12 ∧ qJ 8=5))) ∨
   (qK 6=18 ∧ qK 7=14 ∧ carry qK 7=1 ∧ carry qK (K-8)=0 ∧
    carry qK 8=1 ∧ carry qK (K-9)=0 ∧ carry qK 9=0 ∧
    ((qK 8=0 ∧ qJ 8=1) ∨ (qK 8=2 ∧ qJ 8=5))))) := Iff.rfl
#print axioms Direct196Overflow.COneAOneG42KStepHistory.KStepState

example (t n H J : Nat) (d h j : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,7,16,2])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (g7 : columnSum d n 7=16)
    (g8 : columnSum d n 8=2 ∨ columnSum d n 8=11) :
    ((13≤n ∧ 19≤t ∧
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
    19≤n ∧ 31≤t ∧
    wordPrefix (columnSum j J) 7 ∈ ThreeJHeads) ∧
    ∃ k K, Canonical (orbit 196 (t-3)) k K ∧
      nextWidth (columnSum k K) K=J ∧
      (∀ i,i<J → nextColumns (columnSum k K) K i=columnSum j J i) ∧
      K=J ∧
      ((wordPrefix (columnSum j J) 7=[14,2,8,9,4,3,17] ∧
        wordPrefix (columnSum k K) 7=[7,1,4,4,12,1,8]) ∨
       (wordPrefix (columnSum j J) 7=[14,2,8,18,4,3,17] ∧
        wordPrefix (columnSum k K) 7=[7,1,4,9,2,1,18]) ∨
       (wordPrefix (columnSum j J) 7=[14,11,17,18,13,3,17] ∧
        wordPrefix (columnSum k K) 7=[7,5,18,18,16,1,8])) ∧
      KStepState K (columnSum k K) (columnSum j J) :=
  Direct196Overflow.COneAOneG42KStepHistory.actual_g42_k_step t n H J d h j canG canH canJ headG nextH nextJ mapH mapJ g7 g8
#print axioms Direct196Overflow.COneAOneG42KStepHistory.actual_g42_k_step
