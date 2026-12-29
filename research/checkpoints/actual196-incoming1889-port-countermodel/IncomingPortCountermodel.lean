import P196.Agent104P620Witness.ActualPrefix

/-! SOURCE_ONLY_UNCOMPILED. A closed coefficient-word countermodel to a
port-only incoming-p selection. No assertion of occurrence in orbit196. -/
namespace P196.Actual196NongrowthAdjacency.IncomingPortCountermodel
open DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def sourceWord : Nat → Nat := fun i => [10,7,10,8,8,10,7,10].getD i 0
def imageWord : Nat → Nat := nextColumns sourceWord 8

theorem source_admissible : Admissible 8 sourceWord := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i hi
    have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i hi he
    omega

theorem image_and_carries :
    nextWidth sourceWord 8=9 ∧ DecimalDigits.carry sourceWord 8=1 ∧
    DecimalDigits.carry sourceWord 7=0 ∧
    wordPrefix sourceWord 4=[10,7,10,8] ∧
    wordPrefix imageWord 9=[1,8,8,9,16,9,8,8,1] ∧
    (List.range 5).map (fun i => DecimalDigits.carry imageWord i)=[0,0,0,0,0] ∧
    (List.range 5).map (fun i => DecimalDigits.carry imageWord (9-i))=[0,0,0,1,1] := by
  decide

end P196.Actual196NongrowthAdjacency.IncomingPortCountermodel

#print axioms P196.Actual196NongrowthAdjacency.IncomingPortCountermodel.source_admissible
#print axioms P196.Actual196NongrowthAdjacency.IncomingPortCountermodel.image_and_carries
