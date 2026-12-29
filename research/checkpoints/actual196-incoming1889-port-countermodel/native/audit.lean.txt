import P196.Actual196NongrowthAdjacency.IncomingPortCountermodel

namespace P196.Root95IncomingPortCountermodelAudit
open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Actual196NongrowthAdjacency.IncomingPortCountermodel
set_option autoImplicit false
set_option Elab.async false

example : sourceWord=(fun i => [10,7,10,8,8,10,7,10].getD i 0) := rfl
example : imageWord=nextColumns sourceWord 8 := rfl

example : Admissible 8 sourceWord := by
  exact P196.Actual196NongrowthAdjacency.IncomingPortCountermodel.source_admissible

example :
    nextWidth sourceWord 8=9 ∧ DecimalDigits.carry sourceWord 8=1 ∧
    DecimalDigits.carry sourceWord 7=0 ∧
    wordPrefix sourceWord 4=[10,7,10,8] ∧
    wordPrefix imageWord 9=[1,8,8,9,16,9,8,8,1] ∧
    (List.range 5).map (fun i => DecimalDigits.carry imageWord i)=[0,0,0,0,0] ∧
    (List.range 5).map (fun i => DecimalDigits.carry imageWord (9-i))=[0,0,0,1,1] := by
  exact P196.Actual196NongrowthAdjacency.IncomingPortCountermodel.image_and_carries

end P196.Root95IncomingPortCountermodelAudit

#print axioms P196.Actual196NongrowthAdjacency.IncomingPortCountermodel.source_admissible
#print axioms P196.Actual196NongrowthAdjacency.IncomingPortCountermodel.image_and_carries
