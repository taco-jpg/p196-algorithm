import P196.NeutralNineCap.EightBulkLocalColumns

/-! A fixed ten-row physical-prefix countercontrol for inward propagation
of the six terminal-edge obstruction.

The ten displayed complete rows retain the original word, rightFrameAt,
both actual normalization scans, all exterior guards and the true terminal
columns. Nine full Accept propositions connect consecutive rows. A five-cell
window farther inward follows the real crop at phase7 and remains the
six-clock reference word on all ten rows, with matching actual carries.

This is one explicitly supplied finite path, not a census. It has no
ReturningRightCaps premise, no 304*k closing edge, and no Fields or graph
claim. The phase10 raw terminal is0 while its required target border is5;
the exhibited prefix is not asserted to extend past that boundary.
SOURCE ONLY: the new fixed witness has not been compiled or evaluated.
-/
namespace NeutralNineCap.EightBulkTenRowInteriorCountercontrol

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Consecutive cap rows, with every target reused as the next source.
The middle repetitions display one uniform region. No carry is chosen
independently of the complete source list. -/
def capRow (u : Nat) : List Nat :=
  match u with
  | 1 => [10] ++ List.replicate 14 2 ++ [10,1,2,5]
  | 2 => [0,5] ++ List.replicate 12 4 ++ [5,0,3,4,10]
  | 3 => [10,5,9] ++ List.replicate 11 8 ++ [9,5,3,7,5]
  | 4 => [0,11,18] ++ List.replicate 11 16 ++ [18,10,6,14,10]
  | 5 => [10,2,11,16] ++ List.replicate 10 14 ++ [16,10,7,11,6]
  | 6 => [0,6,3,14] ++ List.replicate 10 10 ++ [14,1,16,2,13]
  | 7 => [10,6,9,8,6] ++ List.replicate 9 2 ++ [6,6,8,9,6]
  | 8 => [13,18,16,12] ++ List.replicate 9 4 ++ [12,12,16,18,12,10]
  | 9 => [4,13,16,10,7] ++ List.replicate 8 8 ++ [7,6,10,16,12,4]
  | 10 => [10,7,14,1,15] ++ List.replicate 8 16 ++ [14,13,1,14,5,9]
  | _ => []

def row (u : Nat) : List Nat := word u ++ capRow u

/-- Absolute source coordinate of the leftmost observed cell. The only
crop in the displayed nine edges is the genuine phase7 crop. -/
def observation (u : Nat) : Nat := if u≤7 then 15 else 14

/-- Each proof checks one supplied complete edge, not a search over rows.
The accepted frame and normalization definitions supply all actual guards. -/
private theorem edge1 :
    Accept (rightFrameAt 1) (row 1) (row 2) := by
  unfold Accept bounded
  decide +kernel
private theorem edge2 :
    Accept (rightFrameAt 2) (row 2) (row 3) := by
  unfold Accept bounded
  decide +kernel
private theorem edge3 :
    Accept (rightFrameAt 3) (row 3) (row 4) := by
  unfold Accept bounded
  decide +kernel
private theorem edge4 :
    Accept (rightFrameAt 4) (row 4) (row 5) := by
  unfold Accept bounded
  decide +kernel
private theorem edge5 :
    Accept (rightFrameAt 5) (row 5) (row 6) := by
  unfold Accept bounded
  decide +kernel
private theorem edge6 :
    Accept (rightFrameAt 6) (row 6) (row 7) := by
  unfold Accept bounded
  decide +kernel
private theorem edge7 :
    Accept (rightFrameAt 7) (row 7) (row 8) := by
  unfold Accept bounded
  decide +kernel
private theorem edge8 :
    Accept (rightFrameAt 8) (row 8) (row 9) := by
  unfold Accept bounded
  decide +kernel
private theorem edge9 :
    Accept (rightFrameAt 9) (row 9) (row 10) := by
  unfold Accept bounded
  decide +kernel

/-- Every readout uses the same complete source row. The six carry
coordinates include both ends of the five-cell observation. -/
private def View (u : Nat) : Prop :=
  ((capRow u).length=19 ∧ (row u).length=27 ∧ bounded (row u) ∧
    8≤observation u ∧ observation u+4<(row u).length) ∧
  (cell (row u) (observation u+0)=sixValue 5 u ∧
   cell (row u) (observation u+1)=sixValue 5 u ∧
   cell (row u) (observation u+2)=sixValue 5 u ∧
   cell (row u) (observation u+3)=sixValue 5 u ∧
   cell (row u) (observation u+4)=sixValue 5 u) ∧
  (lowAt (row u) (rightFrameAt u).lowIn (observation u+0)=sixValue 5 u/10 ∧
   lowAt (row u) (rightFrameAt u).lowIn (observation u+1)=sixValue 5 u/10 ∧
   lowAt (row u) (rightFrameAt u).lowIn (observation u+2)=sixValue 5 u/10 ∧
   lowAt (row u) (rightFrameAt u).lowIn (observation u+3)=sixValue 5 u/10 ∧
   lowAt (row u) (rightFrameAt u).lowIn (observation u+4)=sixValue 5 u/10 ∧
   lowAt (row u) (rightFrameAt u).lowIn (observation u+5)=sixValue 5 u/10) ∧
  (highAt (row u) (rightFrameAt u).highIn (observation u+0)=sixValue 5 u/10 ∧
   highAt (row u) (rightFrameAt u).highIn (observation u+1)=sixValue 5 u/10 ∧
   highAt (row u) (rightFrameAt u).highIn (observation u+2)=sixValue 5 u/10 ∧
   highAt (row u) (rightFrameAt u).highIn (observation u+3)=sixValue 5 u/10 ∧
   highAt (row u) (rightFrameAt u).highIn (observation u+4)=sixValue 5 u/10 ∧
   highAt (row u) (rightFrameAt u).highIn (observation u+5)=sixValue 5 u/10)

private theorem view1 : View 1 := by
  unfold View bounded
  decide +kernel
private theorem view2 : View 2 := by
  unfold View bounded
  decide +kernel
private theorem view3 : View 3 := by
  unfold View bounded
  decide +kernel
private theorem view4 : View 4 := by
  unfold View bounded
  decide +kernel
private theorem view5 : View 5 := by
  unfold View bounded
  decide +kernel
private theorem view6 : View 6 := by
  unfold View bounded
  decide +kernel
private theorem view7 : View 7 := by
  unfold View bounded
  decide +kernel
private theorem view8 : View 8 := by
  unfold View bounded
  decide +kernel
private theorem view9 : View 9 := by
  unfold View bounded
  decide +kernel
private theorem view10 : View 10 := by
  unfold View bounded
  decide +kernel

private theorem views (u : Nat) (hu : 1≤u ∧ u≤10) : View u := by
  have hc : u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨
      u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact view1
  · exact view2
  · exact view3
  · exact view4
  · exact view5
  · exact view6
  · exact view7
  · exact view8
  · exact view9
  · exact view10

/-- One coherent physical prefix has nine original Accept edges and a
strictly interior five-cell reference window on all ten rows. Its absolute
observation moves by exactly the actual target-left crop; both carry arrays
are the true scans with the original inlets.

Consequently, six terminal edges alone cannot rule out every inward
reference window, even a window coherent across the full ten-row local
stencil. This finite witness supplies no complete positive304*k return.
The final clause records the concrete phase10 terminal obstruction for
this particular attempted continuation, without changing any frame. -/
theorem ten_rows_admit_inner_uniform_window :
    (∀ u : Nat, 1≤u ∧ u≤9 →
      Accept (rightFrameAt u) (row u) (row (u+1))) ∧
    (∀ u : Nat, 1≤u ∧ u≤9 →
      observation (u+1)=observation u-(rightFrameAt u).targetLeft.length) ∧
    (∀ u : Nat, 1≤u ∧ u≤10 →
      (capRow u).length=19 ∧ (row u).length=27 ∧ bounded (row u) ∧
      8≤observation u ∧ observation u+4<(row u).length) ∧
    (∀ u d : Nat, 1≤u ∧ u≤10 → d≤4 →
      cell (row u) (observation u+d)=sixValue 5 u) ∧
    (∀ u d : Nat, 1≤u ∧ u≤10 → d≤5 →
      lowAt (row u) (rightFrameAt u).lowIn (observation u+d)=sixValue 5 u/10 ∧
      highAt (row u) (rightFrameAt u).highIn (observation u+d)=sixValue 5 u/10) ∧
    (frameWindow (rightFrameAt 10) (row 10)).getD 27 0=0 ∧
    (rightFrameAt 10).targetLeft=[] ∧ (rightFrameAt 10).targetRight=[5] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    have hc : u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨
        u=6 ∨ u=7 ∨ u=8 ∨ u=9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact edge1
    · exact edge2
    · exact edge3
    · exact edge4
    · exact edge5
    · exact edge6
    · exact edge7
    · exact edge8
    · exact edge9
  · intro u hu
    have hc : u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨
        u=6 ∨ u=7 ∨ u=8 ∨ u=9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro u hu
    exact (views u hu).1
  · intro u d hu hd
    obtain ⟨h0,h1,h2,h3,h4⟩ := (views u hu).2.1
    have hc : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro u d hu hd
    obtain ⟨l0,l1,l2,l3,l4,l5⟩ := (views u hu).2.2.1
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := (views u hu).2.2.2
    have hc : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨l0,h0⟩
    · exact ⟨l1,h1⟩
    · exact ⟨l2,h2⟩
    · exact ⟨l3,h3⟩
    · exact ⟨l4,h4⟩
    · exact ⟨l5,h5⟩
  · decide +kernel
  · rfl
  · rfl

#print axioms ten_rows_admit_inner_uniform_window
end NeutralNineCap.EightBulkTenRowInteriorCountercontrol
