import P196.NeutralNineCap.EightBulkLocalColumns

/-! A fixed finite-prefix countercontrol for propagating the six terminal
edges to arbitrary inward observations.

The seven displayed complete rows retain the original word, rightFrameAt,
both actual normalization scans, all exterior guards and the true terminal
columns. Six full Accept propositions connect consecutive rows. A five-cell
window farther inward remains the six-clock reference word throughout all
seven rows, with the matching actual forward and reverse carries.

This is one explicitly supplied finite path, not a census. It has no
ReturningRightCaps premise, no 304*k closing edge, no Fields or graph claim,
and no physical full-return realization. The path is not six-periodic.
SOURCE ONLY: the new fixed witness has not been compiled or evaluated.
-/
namespace NeutralNineCap.EightBulkSixEdgeInteriorCountercontrol

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- These are the consecutive targets of the same six original edges.
The repeated middle blocks record a uniform region; no carry is supplied
independently of the complete source list. -/
def capRow (u : Nat) : List Nat :=
  match u with
  | 1 => [10] ++ List.replicate 10 2 ++ [10,1,2,5]
  | 2 => [0,5] ++ List.replicate 8 4 ++ [5,0,3,4,10]
  | 3 => [10,5,9] ++ List.replicate 7 8 ++ [9,5,3,7,5]
  | 4 => [0,11,18] ++ List.replicate 7 16 ++ [18,10,6,14,10]
  | 5 => [10,2,11,16] ++ List.replicate 6 14 ++ [16,10,7,11,6]
  | 6 => [0,6,3,14] ++ List.replicate 6 10 ++ [14,1,16,2,13]
  | 7 => [10,6,9,8,6] ++ List.replicate 5 2 ++ [6,6,8,9,6]
  | _ => []

def row (u : Nat) : List Nat := word u ++ capRow u

/-- Exactly one closed acceptance proposition is checked at each source
phase. This does not enumerate possible cap rows or assert any closing
continuation. The lists include the complete eight-cell E8 prefix. -/
private theorem edge1 :
    Accept (rightFrameAt 1) (row 1) (row 2) := by
  decide +kernel
private theorem edge2 :
    Accept (rightFrameAt 2) (row 2) (row 3) := by
  decide +kernel
private theorem edge3 :
    Accept (rightFrameAt 3) (row 3) (row 4) := by
  decide +kernel
private theorem edge4 :
    Accept (rightFrameAt 4) (row 4) (row 5) := by
  decide +kernel
private theorem edge5 :
    Accept (rightFrameAt 5) (row 5) (row 6) := by
  decide +kernel
private theorem edge6 :
    Accept (rightFrameAt 6) (row 6) (row 7) := by
  decide +kernel

/-- All predicates below sample the same complete row. In particular,
the six carry positions include both ends of the five-cell observation. -/
private def View (u : Nat) : Prop :=
  (capRow u).length=15 ∧ (row u).length=23 ∧ bounded (row u) ∧
  (cell (row u) 13=sixValue 5 u ∧
   cell (row u) 14=sixValue 5 u ∧
   cell (row u) 15=sixValue 5 u ∧
   cell (row u) 16=sixValue 5 u ∧
   cell (row u) 17=sixValue 5 u) ∧
  (lowAt (row u) (rightFrameAt u).lowIn 13=sixValue 5 u/10 ∧
   lowAt (row u) (rightFrameAt u).lowIn 14=sixValue 5 u/10 ∧
   lowAt (row u) (rightFrameAt u).lowIn 15=sixValue 5 u/10 ∧
   lowAt (row u) (rightFrameAt u).lowIn 16=sixValue 5 u/10 ∧
   lowAt (row u) (rightFrameAt u).lowIn 17=sixValue 5 u/10 ∧
   lowAt (row u) (rightFrameAt u).lowIn 18=sixValue 5 u/10) ∧
  (highAt (row u) (rightFrameAt u).highIn 13=sixValue 5 u/10 ∧
   highAt (row u) (rightFrameAt u).highIn 14=sixValue 5 u/10 ∧
   highAt (row u) (rightFrameAt u).highIn 15=sixValue 5 u/10 ∧
   highAt (row u) (rightFrameAt u).highIn 16=sixValue 5 u/10 ∧
   highAt (row u) (rightFrameAt u).highIn 17=sixValue 5 u/10 ∧
   highAt (row u) (rightFrameAt u).highIn 18=sixValue 5 u/10)

private theorem view1 : View 1 := by decide +kernel
private theorem view2 : View 2 := by decide +kernel
private theorem view3 : View 3 := by decide +kernel
private theorem view4 : View 4 := by decide +kernel
private theorem view5 : View 5 := by decide +kernel
private theorem view6 : View 6 := by decide +kernel
private theorem view7 : View 7 := by decide +kernel

private theorem views (u : Nat) (hu : 1≤u ∧ u≤7) : View u := by
  have hc : u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact view1
  · exact view2
  · exact view3
  · exact view4
  · exact view5
  · exact view6
  · exact view7

/-- The same finite physical path admits an inward uniform five-cell
window on every one of its seven rows. Thus the six terminal edges alone
cannot imply the absence of every inward reference buffer. The observation
starts at cap index5, ends at cap index9, and lies strictly inside the cap.
Its upper pair ends five cells before the actual terminal source cell.

This theorem does not extend the path to a complete return or assert a
global Fields supplier. All rows, carries and full edge guards are fixed
by the explicit path above. -/
theorem six_edges_admit_inner_uniform_window :
    (∀ u : Nat, 1≤u ∧ u≤6 →
      Accept (rightFrameAt u) (row u) (row (u+1))) ∧
    (∀ u : Nat, 1≤u ∧ u≤6 →
      (rightFrameAt u).targetLeft.length=0) ∧
    (∀ u : Nat, 1≤u ∧ u≤7 →
      (capRow u).length=15 ∧ (row u).length=23 ∧ bounded (row u)) ∧
    (∀ u i : Nat, 1≤u ∧ u≤7 → 13≤i ∧ i≤17 →
      cell (row u) i=sixValue 5 u) ∧
    (∀ u i : Nat, 1≤u ∧ u≤7 → 13≤i ∧ i≤18 →
      lowAt (row u) (rightFrameAt u).lowIn i=sixValue 5 u/10 ∧
      highAt (row u) (rightFrameAt u).highIn i=sixValue 5 u/10) ∧
    row 1≠row 7 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    have hc : u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact edge1
    · exact edge2
    · exact edge3
    · exact edge4
    · exact edge5
    · exact edge6
  · intro u hu
    have hc : u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro u hu
    have h := views u hu
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro u i hu hi
    obtain ⟨h13,h14,h15,h16,h17⟩ := (views u hu).2.2.2.1
    have hc : i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro u i hu hi
    obtain ⟨l13,l14,l15,l16,l17,l18⟩ := (views u hu).2.2.2.2.1
    obtain ⟨h13,h14,h15,h16,h17,h18⟩ := (views u hu).2.2.2.2.2
    have hc : i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨l13,h13⟩
    · exact ⟨l14,h14⟩
    · exact ⟨l15,h15⟩
    · exact ⟨l16,h16⟩
    · exact ⟨l17,h17⟩
    · exact ⟨l18,h18⟩
  · decide +kernel

#print axioms six_edges_admit_inner_uniform_window
end NeutralNineCap.EightBulkSixEdgeInteriorCountercontrol
