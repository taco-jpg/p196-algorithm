import P196.Direct196Overflow.COneAOneG47SecondJHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[14,2,8,18,8,18,15]) :
    13≤n ∧ 19≤t ∧
    ∃ a A b B c C,
      Canonical (orbit 196 (t-1)) a A ∧
      Canonical (orbit 196 (t-2)) b B ∧
      Canonical (orbit 196 (t-3)) c C ∧
      nextWidth (columnSum a A) A=n ∧
      nextWidth (columnSum b B) B=A ∧
      nextWidth (columnSum c C) C=B ∧
      (∀ i,i<n → nextColumns (columnSum a A) A i=columnSum d n i) ∧
      (∀ i,i<A → nextColumns (columnSum b B) B i=columnSum a A i) ∧
      (∀ i,i<B → nextColumns (columnSum c C) C i=columnSum b B i) ∧
      wordPrefix (columnSum a A) 7=[7,1,4,9,4,9,7] ∧
      wordPrefix (columnSum b B) 7=[3,10,11,14,1,9,13] ∧
      wordPrefix (columnSum c C) 7 ∈ [[12,7,4,9,11,7,6],[12,7,4,9,11,7,15],[12,7,4,9,11,16,6],[12,7,4,9,11,16,15],[12,16,4,9,11,7,6],[12,16,4,9,11,7,15],[12,16,4,9,11,16,6],[12,16,4,9,11,16,15]] ∧
      A=n ∧ B=A ∧ C+1=B ∧
      carry (columnSum a A) A=0 ∧
      carry (columnSum b B) B=0 ∧
      carry (columnSum c C) C=1 :=
  Direct196Overflow.COneAOneG47SecondJHistory.actual_second_j_ancestors t n d can head
#print axioms Direct196Overflow.COneAOneG47SecondJHistory.actual_second_j_ancestors

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[14,2,8,18,8,18,15])
    (one : columnSum d n 7=1) (nine : columnSum d n 8=9) :
    17≤n ∧ 27≤t ∧
    ∃ a A b B c C,
      Canonical (orbit 196 (t-1)) a A ∧
      Canonical (orbit 196 (t-2)) b B ∧
      Canonical (orbit 196 (t-3)) c C ∧
      nextWidth (columnSum a A) A=n ∧
      nextWidth (columnSum b B) B=A ∧
      nextWidth (columnSum c C) C=B ∧
      (∀ i,i<n → nextColumns (columnSum a A) A i=columnSum d n i) ∧
      (∀ i,i<A → nextColumns (columnSum b B) B i=columnSum a A i) ∧
      (∀ i,i<B → nextColumns (columnSum c C) C i=columnSum b B i) ∧
      wordPrefix (columnSum a A) 7=[7,1,4,9,4,9,7] ∧
      wordPrefix (columnSum b B) 7=[3,10,11,14,1,9,13] ∧
      wordPrefix (columnSum c C) 7 ∈ [[12,7,4,9,11,7,6],[12,7,4,9,11,7,15],[12,7,4,9,11,16,6],[12,7,4,9,11,16,15],[12,16,4,9,11,7,6],[12,16,4,9,11,7,15],[12,16,4,9,11,16,6],[12,16,4,9,11,16,15]] ∧
      A=n ∧ B=A ∧ C+1=B ∧
      carry (columnSum a A) A=0 ∧
      carry (columnSum b B) B=0 ∧
      carry (columnSum c C) C=1 ∧
      columnSum a A 7=10 ∧ columnSum a A 8=14 ∧
      carry (columnSum a A) 7=0 ∧ carry (columnSum a A) (A-7)=1 ∧
      carry (columnSum a A) 8=1 ∧ carry (columnSum a A) (A-8)=1 ∧
      carry (columnSum a A) 9=1 ∧ carry (columnSum a A) (A-9)=0 ∧
      columnSum b B 7=14 ∧ columnSum b B 8=16 ∧
      carry (columnSum b B) 7=1 ∧ carry (columnSum b B) (B-7)=1 ∧
      carry (columnSum b B) 8=1 ∧ carry (columnSum b B) (B-8)=1 ∧
      carry (columnSum b B) 9=1 ∧ carry (columnSum b B) (B-9)=1 ∧
      (columnSum c C 7=8 ∨ columnSum c C 7=17) ∧
      (columnSum c C 8=8 ∨ columnSum c C 8=17) ∧
      carry (columnSum c C) 7=columnSum c C 6/10 ∧
      carry (columnSum c C) (C-7)=columnSum c C 7/10 ∧
      carry (columnSum c C) 8=columnSum c C 7/10 ∧
      carry (columnSum c C) (C-8)=columnSum c C 8/10 ∧
      carry (columnSum c C) 9=columnSum c C 8/10 :=
  Direct196Overflow.COneAOneG47SecondJHistory.actual_second_j_history t n d can head one nine
#print axioms Direct196Overflow.COneAOneG47SecondJHistory.actual_second_j_history
