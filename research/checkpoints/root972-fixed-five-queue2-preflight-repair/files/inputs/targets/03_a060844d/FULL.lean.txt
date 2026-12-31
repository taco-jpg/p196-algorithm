import P196.Direct196Overflow.COneAOneFiveParentActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneFiveParentFinite
set_option autoImplicit false
example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[1,7,7,8,14,14,9]) :
    14≤n ∧ 21≤t ∧
    ∃ a A b B c C e E f F,
      Canonical (orbit 196 (t-1)) a A ∧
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
      carry (columnSum a A) A=1 ∧ A+1=n :=
  Direct196Overflow.COneAOneFiveParentActual.actual_c1a1_five_parents t n d can head
#print axioms Direct196Overflow.COneAOneFiveParentActual.actual_c1a1_five_parents
