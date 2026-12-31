import P196.CapI18LowOneExplicitHistories

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open CapI18LowOneExplicitHistories

example :
    (∀ σ : Fin 2, ∀ i : Fin 15,
      10^(widthAt σ.val i.val-1)≤numberAt σ.val i.val ∧
      numberAt σ.val i.val<10^widthAt σ.val i.val) ∧
    (∀ σ : Fin 2, ∀ i : Fin 14,
      numberAt σ.val (i.val+1)=numberAt σ.val i.val+
        reverseAux (numberAt σ.val i.val) 0 (widthAt σ.val i.val)) ∧
    (∀ σ : Fin 2, (List.range 15).map
      (fun i => foldedWord (numberAt σ.val i) (widthAt σ.val i))=
        sampleFoldedWords.getD σ.val []) ∧
    (∀ σ : Fin 2, (List.range 14).map
      (fun i => foldedCarry (numberAt σ.val i) (widthAt σ.val i)
        (widthAt σ.val i))=sampleModes) :=
  CapI18LowOneExplicitHistories.explicit_full_histories

#check @CapI18LowOneExplicitHistories.explicit_full_histories
#print axioms CapI18LowOneExplicitHistories.explicit_full_histories

example :
    (∀ σ : Fin 2,
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 6=15 ∧
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 7=10 ∧
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 8=11 ∧
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 9=18 ∧
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 10=1 ∧
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 11=9 ∧
      foldedColumn (numberAt σ.val 4) (widthAt σ.val 4) 11=9 ∧
      foldedColumn (numberAt σ.val 7) (widthAt σ.val 7) 6=3 ∧
      foldedColumn (numberAt σ.val 10) (widthAt σ.val 10) 6=9 ∧
      foldedColumn (numberAt σ.val 10) (widthAt σ.val 10) 7=14 ∧
      foldedColumn (numberAt σ.val 10) (widthAt σ.val 10) 8=17 ∧
      foldedColumn (numberAt σ.val 10) (widthAt σ.val 10) 9=2 ∧
      foldedColumn (numberAt σ.val 14) (widthAt σ.val 14) 5=8 ∧
      foldedColumn (numberAt σ.val 14) (widthAt σ.val 14) 6=5 ∧
      foldedColumn (numberAt σ.val 14) (widthAt σ.val 14) 7=2 ∧
      foldedColumn (numberAt σ.val 14) (widthAt σ.val 14) 8=4 ∧
      foldedColumn (numberAt σ.val 13) (widthAt σ.val 13) 8=3 ∧
      foldedColumn (numberAt σ.val 1) (widthAt σ.val 1) 10=12 ∧
      foldedColumn (numberAt σ.val 1) (widthAt σ.val 1) 11=4 ∧
      foldedColumn (numberAt σ.val 2) (widthAt σ.val 2) 10=11 ∧
      foldedColumn (numberAt σ.val 2) (widthAt σ.val 2) 11=7 ∧
      foldedCarry (numberAt σ.val 3) (widthAt σ.val 3) (widthAt σ.val 3-11)=1 ∧
      foldedCarry (numberAt σ.val 3) (widthAt σ.val 3) (widthAt σ.val 3-12)=1) ∧
    (foldedColumn (numberAt 0 7) (widthAt 0 7) 10=2 ∧
      foldedColumn (numberAt 0 10) (widthAt 0 10) 10=5 ∧
      foldedColumn (numberAt 0 13) (widthAt 0 13) 9=5 ∧
      foldedColumn (numberAt 0 14) (widthAt 0 14) 9=8) ∧
    (foldedColumn (numberAt 1 7) (widthAt 1 7) 10=5 ∧
      foldedColumn (numberAt 1 10) (widthAt 1 10) 10=8 ∧
      foldedColumn (numberAt 1 13) (widthAt 1 13) 9=6 ∧
      foldedColumn (numberAt 1 14) (widthAt 1 14) 9=9) :=
  CapI18LowOneExplicitHistories.selected_low_one_fields

#check @CapI18LowOneExplicitHistories.selected_low_one_fields
#print axioms CapI18LowOneExplicitHistories.selected_low_one_fields

#check @CapI18LowOneExplicitHistories.explicit_full_histories
#check @CapI18LowOneExplicitHistories.selected_low_one_fields
