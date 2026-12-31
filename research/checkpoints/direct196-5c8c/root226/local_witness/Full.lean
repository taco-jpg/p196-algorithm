import P196.Direct196Overflow.COneAOnePhysicalCompletions
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Direct196Overflow.COneAOnePhysicalCompletions
set_option autoImplicit false
example (variant : Fin 5) :
    Direct196Overflow.COneAOnePhysicalCompletions.growWord variant = if variant.val=0 then [10,6,1,7,7,7,11,9,0,0,0,0,0,0,0,0,0,0,0,0,9,11,7,7,7,1,6,10] else 
  if variant.val=1 then [10,6,1,7,7,7,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,7,7,7,1,6,10] else 
  if variant.val=2 then [10,6,1,7,7,7,2,1,0,0,0,0,0,0,0,0,0,0,0,0,1,2,7,7,7,1,6,10] else 
  if variant.val=3 then [10,6,1,7,7,7,2,2,0,0,0,0,0,0,0,0,0,0,0,0,2,2,7,7,7,1,6,10] else 
  [10,6,1,7,7,7,2,7,11,9,0,0,0,0,0,0,0,0,9,11,7,2,7,7,7,1,6,10] := rfl
example (variant : Fin 5) (i : Nat) :
    Direct196Overflow.COneAOnePhysicalCompletions.gRow variant i = (growWord variant).getD i 0 := rfl
example (variant : Fin 5) :
    Direct196Overflow.COneAOnePhysicalCompletions.rRow variant = nextColumns (gRow variant) 28 := rfl
example (variant : Fin 5) :
    Direct196Overflow.COneAOnePhysicalCompletions.pRow variant = nextColumns (rRow variant) 29 := rfl
example (variant : Fin 5) :
    Direct196Overflow.COneAOnePhysicalCompletions.currentRow variant = nextColumns (pRow variant) 29 := rfl
example (variant : Fin 5) :
    Direct196Overflow.COneAOnePhysicalCompletions.eighthValue variant = [1,2,3,4,9].getD variant.val 0 := rfl
example (variant : Fin 5) :
    Admissible 28 (gRow variant) ∧
    Admissible 29 (rRow variant) ∧
    Admissible 29 (pRow variant) ∧
    Admissible 29 (currentRow variant) ∧
    nextWidth (gRow variant) 28=29 ∧
    nextWidth (rRow variant) 29=29 ∧
    nextWidth (pRow variant) 29=29 ∧
    (∀ i,i<29 → nextColumns (gRow variant) 28 i=rRow variant i) ∧
    (∀ i,i<29 → nextColumns (rRow variant) 29 i=pRow variant i) ∧
    (∀ i,i<29 → nextColumns (pRow variant) 29 i=currentRow variant i) ∧
    wordPrefix (rRow variant) 7=[1,7,7,8,14,14,9] ∧
    wordPrefix (pRow variant) 7=[2,14,14,17,9,9,9] ∧
    wordPrefix (currentRow variant) 7=[5,9,10,15,9,9,9] ∧
    carry (rRow variant) 7=1 ∧ carry (rRow variant) (29-7)=0 ∧
    carry (pRow variant) 7=1 ∧ carry (pRow variant) (29-7)=0 ∧
    rRow variant 7=eighthValue variant :=
  Direct196Overflow.COneAOnePhysicalCompletions.physical_completions variant
example :
    rRow ⟨4,by decide⟩ 7=9 ∧ rRow ⟨4,by decide⟩ 8=9 ∧
      rRow ⟨4,by decide⟩ 9=1 :=
  Direct196Overflow.COneAOnePhysicalCompletions.nine_pair_can_exit
#print axioms Direct196Overflow.COneAOnePhysicalCompletions.growWord
#print axioms Direct196Overflow.COneAOnePhysicalCompletions.gRow
#print axioms Direct196Overflow.COneAOnePhysicalCompletions.rRow
#print axioms Direct196Overflow.COneAOnePhysicalCompletions.pRow
#print axioms Direct196Overflow.COneAOnePhysicalCompletions.currentRow
#print axioms Direct196Overflow.COneAOnePhysicalCompletions.eighthValue
#print axioms Direct196Overflow.COneAOnePhysicalCompletions.physical_completions
#print axioms Direct196Overflow.COneAOnePhysicalCompletions.nine_pair_can_exit
