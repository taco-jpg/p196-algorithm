import P196.ConstructionI5NineExplicitHistory

open ConstructionI5NineExplicitHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    (∀ i : Fin 15,
      10^(widthAt i.val-1)≤numberAt i.val ∧
      numberAt i.val<10^widthAt i.val) ∧
    (∀ i : Fin 14,
      numberAt (i.val+1)=numberAt i.val+
        reverseAux (numberAt i.val) 0 (widthAt i.val)) ∧
    (List.range 15).map
      (fun i => foldedWord (numberAt i) (widthAt i))=sampleFoldedWords := by
  exact ConstructionI5NineExplicitHistory.explicit_full_history

#check @ConstructionI5NineExplicitHistory.explicit_full_history
#print axioms ConstructionI5NineExplicitHistory.explicit_full_history

example :
    foldedColumn (numberAt 3) (widthAt 3) 7=11 ∧
    foldedColumn (numberAt 3) (widthAt 3) 8=8 ∧
    foldedColumn (numberAt 3) (widthAt 3) 9=5 ∧
    foldedColumn (numberAt 3) (widthAt 3) 12=9 ∧
    foldedColumn (numberAt 7) (widthAt 7) 6=3 ∧
    foldedColumn (numberAt 10) (widthAt 10) 6=9 ∧
    foldedColumn (numberAt 10) (widthAt 10) 7=9 ∧
    foldedColumn (numberAt 10) (widthAt 10) 8=12 ∧
    foldedColumn (numberAt 10) (widthAt 10) 9=9 ∧
    foldedColumn (numberAt 10) (widthAt 10) 10=9 ∧
    foldedColumn (numberAt 10) (widthAt 10) 11=9 ∧
    foldedColumn (numberAt 10) (widthAt 10) 12=9 ∧
    foldedColumn (numberAt 14) (widthAt 14) 5=7 := by
  exact ConstructionI5NineExplicitHistory.selected_nine_fields

#check @ConstructionI5NineExplicitHistory.selected_nine_fields
#print axioms ConstructionI5NineExplicitHistory.selected_nine_fields

#check @ConstructionI5NineExplicitHistory.explicit_full_history
#check @ConstructionI5NineExplicitHistory.selected_nine_fields
