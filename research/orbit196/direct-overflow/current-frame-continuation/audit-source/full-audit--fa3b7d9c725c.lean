import P196.Direct196Overflow.COneAOneActualNextStep
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneLiveParentFinite
open Direct196Overflow.COneOnePairedNine
set_option autoImplicit false
example (t n : Nat) (d r p current : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[10,15,1,16,16,7,11])
    (adR : Admissible (n+1) r) (adP : Admissible (n+1) p)
    (zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)
    (mapG : ∀ i,i<n+1 → nextColumns (columnSum d n) n i=r i)
    (mapR : ∀ i,i<n+1 → nextColumns r (n+1) i=p i)
    (mapP : ∀ i,i<n+1 → nextColumns p (n+1) i=current i)
    (cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9) :
    14≤n ∧ 21≤t ∧ r 8=9 ∧ r 9=9 ∧ r 10=9 ∧
    p 7=9 ∧ p 8=9 ∧ p 9=9 ∧ p 10=9 ∧
    OneZeroCut (n+1) 11 r p ∧
    ∃ a A b B c C e E f F,
      (Canonical (orbit 196 (t-1)) a A ∧
      Canonical (orbit 196 (t-2)) b B ∧
      Canonical (orbit 196 (t-3)) c C ∧
      Canonical (orbit 196 (t-4)) e E ∧
      Canonical (orbit 196 (t-5)) f F ∧
      nextWidth (columnSum a A) A=n ∧
      nextWidth (columnSum b B) B=A ∧
      nextWidth (columnSum c C) C=B ∧
      nextWidth (columnSum e E) E=C ∧
      nextWidth (columnSum f F) F=E ∧
      (∀ i,i<n → nextColumns (columnSum a A) A i=columnSum d n i) ∧
      (∀ i,i<A → nextColumns (columnSum b B) B i=columnSum a A i) ∧
      (∀ i,i<B → nextColumns (columnSum c C) C i=columnSum b B i) ∧
      (∀ i,i<C → nextColumns (columnSum e E) E i=columnSum c C i) ∧
      (∀ i,i<E → nextColumns (columnSum f F) F i=columnSum e E i) ∧
      wordPrefix (columnSum a A) 7=[5,7,10,17,17,13,5] ∧
      wordPrefix (columnSum b B) 7 ∈ LiveParentHeads ∧
      carry (columnSum a A) A=0 ∧ A=n ∧
      carry (columnSum b B) B=1 ∧ B+1=A ∧
      carry (columnSum a A) 7=0 ∧ carry (columnSum a A) (A-7)=0 ∧
      columnSum a A 7=3 ∧ columnSum a A 8=11 ∧
      7≤columnSum a A 9 ∧ columnSum a A 9≤9 ∧
      carry (columnSum a A) 9=1 ∧ carry (columnSum a A) (A-9)=0 ∧
      columnSum d n 7=7 ∧ columnSum d n 8=2 ∧
      (columnSum b B 7=3 ∨ columnSum b B 7=12) ∧
      (columnSum b B 8=8 ∨ columnSum b B 8=17)) ∧
      (columnSum b B 8=17 ∧ columnSum b B 9=9 ∧
       columnSum a A 9=7 ∧ columnSum d n 9=16 ∧
       carry (columnSum b B) 9=1 ∧
       carry (columnSum b B) (B-9)=0 ∧
       carry (columnSum b B) (B-10)=0 ∧
       carry (columnSum a A) (A-10)=1) ∧
      ((columnSum b B 10=1 ∧ columnSum a A 10=11 ∧ columnSum d n 10=2 ∧
        carry (columnSum a A) (A-11)=0 ∧ carry (columnSum d n) (n-10)=0) ∨
       (columnSum b B 10=5 ∧ columnSum a A 10=15 ∧ columnSum d n 10=11 ∧
        carry (columnSum a A) (A-11)=1 ∧ carry (columnSum d n) (n-10)=1)) ∧
      carry (columnSum b B) 11=0 ∧ carry (columnSum a A) 11=1 ∧
      1≤r 11 ∧ (r 11≤4 ∨ r 11=9) ∧
      (columnSum b B 10=1 → r 11=3 ∨ r 11=4 ∨ r 11=9) ∧
      ((r 11=1 ∨ r 11=2) → columnSum b B 10=5) :=
  Direct196Overflow.COneAOneActualNextStep.actual_live_parent_next_step t n d r p current can head adR adP zeroR zeroP mapG mapR mapP cut nine
#print axioms Direct196Overflow.COneAOneActualNextStep.actual_live_parent_next_step
