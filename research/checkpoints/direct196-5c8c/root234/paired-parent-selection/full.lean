import P196.Direct196Overflow.COneAOnePairedParentSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneFiveParentFinite
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOnePairedParentSelection
set_option autoImplicit false
example : FourPairedParentHeads =
  [[10,6,10,7,7,7,11],
   [10,15,1,16,7,16,2],
   [10,15,1,16,16,7,11],
   [10,15,1,16,16,16,11]] := rfl
#print axioms Direct196Overflow.COneAOnePairedParentSelection.FourPairedParentHeads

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
    14≤n ∧ 21≤t ∧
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
      wordPrefix (columnSum a A) 7 ∈ FiveParentHeads ∧
      carry (columnSum a A) A=1 ∧ A+1=n) ∧
      wordPrefix (columnSum a A) 7 ∈ FourPairedParentHeads ∧
      columnSum d n 8=9 ∧ p 7=9 ∧ p 8=9 ∧
      OneZeroCut n 9 (columnSum d n) p ∧
      (columnSum a A 7=7 ∨ columnSum a A 7=16) ∧
      (columnSum a A 8=2 ∨ columnSum a A 8=11) ∧
      ((wordPrefix (columnSum a A) 7=[10,15,1,16,7,16,2] ∨
        wordPrefix (columnSum a A) 7=[10,15,1,16,16,16,11]) →
        columnSum a A 7=16) :=
  Direct196Overflow.COneAOnePairedParentSelection.actual_c1a1_paired_parent_selection t n d p current can head adP zeroR zeroP mapR mapP cut nine
#print axioms Direct196Overflow.COneAOnePairedParentSelection.actual_c1a1_paired_parent_selection
