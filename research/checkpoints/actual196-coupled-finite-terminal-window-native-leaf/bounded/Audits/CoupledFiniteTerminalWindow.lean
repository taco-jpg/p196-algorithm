import P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow
namespace P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.FullAudit
open SevenColumn
open P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow
set_option autoImplicit false
set_option Elab.async false
example : rows=[[5,7,6,3,4],[12,12,13,9,7],[6,6,7,9,16],[13,12,15,9,13],[8,6,12,0,7],[9,14,9,3,7],[9,4,4,13,10],[9,9,9,7,2],[9,9,9,15,5]] := rfl
example : ordinaryCuts=[[0,0,0,0,0,0],[1,1,1,1,1,0],[1,0,0,0,0,1],[1,1,1,1,1,1],[0,0,0,1,0,0],[0,0,1,1,0,0],[1,1,0,0,1,1],[1,1,1,1,0,0],[1,1,1,1,1,0]] := rfl
example : reflectedCuts=[[0,0,0,0,0,0],[1,1,1,0,0,1],[0,0,0,1,1,1],[1,1,1,1,1,0],[0,0,1,0,0,0],[1,1,0,0,0,0],[0,0,0,1,1,1],[0,0,0,0,0,1],[1,1,1,1,0,0]] := rfl
example : finiteWord=[9,9,9,7,2] := rfl
example : CutLinks ↔ (∀ r : Fin 9, ∀ j : Fin 5,
    (rows.getD r.val []).getD j.val 0<19 ∧
    (ordinaryCuts.getD r.val []).getD j.val 0<2 ∧
    (reflectedCuts.getD r.val []).getD j.val 0<2 ∧
    (ordinaryCuts.getD r.val []).getD (j.val+1) 0<2 ∧
    (reflectedCuts.getD r.val []).getD (j.val+1) 0<2 ∧
    (ordinaryCuts.getD r.val []).getD (j.val+1) 0=
      carry ((rows.getD r.val []).getD j.val 0)
        ((ordinaryCuts.getD r.val []).getD j.val 0) ∧
    (reflectedCuts.getD r.val []).getD j.val 0=
      carry ((rows.getD r.val []).getD j.val 0)
        ((reflectedCuts.getD r.val []).getD (j.val+1) 0)) := Iff.rfl
example : CutLinks := cut_links
example :
    OverflowTail [12,12,13,9,7] [5,7,6,3,4] 7 0 0 ∧
    NoOverflow [6,6,7,9,16] [12,12,13,9,7] 1 1 ∧
    NoOverflow [13,12,15,9,13] [6,6,7,9,16] 1 0 ∧
    NoOverflow [8,6,12,0,7] [13,12,15,9,13] 1 1 ∧
    OverflowTail [9,14,9,3,7] [8,6,12,0,7] 1 0 0 ∧
    OverflowTail [9,4,4,13,10] [9,14,9,3,7] 9 0 1 ∧
    NoOverflow [9,9,9,7,2] [9,4,4,13,10] 1 0 ∧
    NoOverflow [9,9,9,15,5] [9,9,9,7,2] 1 0 ∧
    NoOverflow [0,0,0,11,11] [9,9,9,15,5] 1 1 := nine_original_relations
#check P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.rows
#print axioms P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.rows
#check P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.ordinaryCuts
#print axioms P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.ordinaryCuts
#check P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.reflectedCuts
#print axioms P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.reflectedCuts
#check P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.finiteWord
#print axioms P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.finiteWord
#check P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.CutLinks
#print axioms P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.CutLinks
#check P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.cut_links
#print axioms P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.cut_links
#check P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.nine_original_relations
#print axioms P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.nine_original_relations
end P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.FullAudit
