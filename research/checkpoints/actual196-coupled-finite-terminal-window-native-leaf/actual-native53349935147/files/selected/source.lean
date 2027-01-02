import P196.Agent104P620Witness.PrefixInverse

/-!
SOURCE_ONLY_UNCOMPILED.
A complete finite local terminal witness in unchanged original prefix relations.
Rows are Q,A,F,E,V,U,G,O,Eout; the last two maps are O to Eout to D.
All five columns and linked carry directions are certified.
No whole Admissible rows, actual196 occurrence, centre completion, or global
branch exclusion is asserted. The separate original grammar bridge is pending.
-/
namespace P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def rows : List (List Nat) := [[5,7,6,3,4],[12,12,13,9,7],[6,6,7,9,16],[13,12,15,9,13],[8,6,12,0,7],[9,14,9,3,7],[9,4,4,13,10],[9,9,9,7,2],[9,9,9,15,5]]
def ordinaryCuts : List (List Nat) := [[0,0,0,0,0,0],[1,1,1,1,1,0],[1,0,0,0,0,1],[1,1,1,1,1,1],[0,0,0,1,0,0],[0,0,1,1,0,0],[1,1,0,0,1,1],[1,1,1,1,0,0],[1,1,1,1,1,0]]
def reflectedCuts : List (List Nat) := [[0,0,0,0,0,0],[1,1,1,0,0,1],[0,0,0,1,1,1],[1,1,1,1,1,0],[0,0,1,0,0,0],[1,1,0,0,0,0],[0,0,0,1,1,1],[0,0,0,0,0,1],[1,1,1,1,0,0]]
def finiteWord : List Nat := [9,9,9,7,2]

def CutLinks : Prop :=
  ∀ r : Fin 9, ∀ j : Fin 5,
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
        ((reflectedCuts.getD r.val []).getD (j.val+1) 0)

theorem cut_links : CutLinks := by
  unfold CutLinks rows ordinaryCuts reflectedCuts
  decide

theorem nine_original_relations :
    OverflowTail [12,12,13,9,7] [5,7,6,3,4] 7 0 0 ∧
    NoOverflow [6,6,7,9,16] [12,12,13,9,7] 1 1 ∧
    NoOverflow [13,12,15,9,13] [6,6,7,9,16] 1 0 ∧
    NoOverflow [8,6,12,0,7] [13,12,15,9,13] 1 1 ∧
    OverflowTail [9,14,9,3,7] [8,6,12,0,7] 1 0 0 ∧
    OverflowTail [9,4,4,13,10] [9,14,9,3,7] 9 0 1 ∧
    NoOverflow [9,9,9,7,2] [9,4,4,13,10] 1 0 ∧
    NoOverflow [9,9,9,15,5] [9,9,9,7,2] 1 0 ∧
    NoOverflow [0,0,0,11,11] [9,9,9,15,5] 1 1 := by
  exact ⟨overflowTailPred_mem_iff.mp (by decide),
    noOverflowPred_mem_iff.mp (by decide),
    noOverflowPred_mem_iff.mp (by decide),
    noOverflowPred_mem_iff.mp (by decide),
    overflowTailPred_mem_iff.mp (by decide),
    overflowTailPred_mem_iff.mp (by decide),
    noOverflowPred_mem_iff.mp (by decide),
    noOverflowPred_mem_iff.mp (by decide),
    noOverflowPred_mem_iff.mp (by decide)⟩

#print axioms P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.cut_links
#print axioms P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow.nine_original_relations
end P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow
