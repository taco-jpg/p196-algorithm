import P196.UniformSixRelaxationProbe.First228OriginalSavedSixPath
import P196.UniformTwoCap.Geometry

/-!
Explicit interior origin room for the already accepted original SavedSix
path. The stronger window bound is q+n+4+152 <= N. The original terminal
152 interval is not promoted to any stronger-margin or product-entry claim.

Only the exact origin shift is new arithmetic. The two finite-path wrappers
call the accepted path theorems directly; they do not repeat their induction.
No inherited product completeness, monitor admissibility, closing SeedId,
extra uniform-tail extension, or full-return product path is asserted.
-/
namespace UniformSixRelaxationProbe.First228OriginalSavedSixInterior

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle
open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage
open FiniteNormalizedFourHistoryEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The exact20-cell staircase advances one block after152 time steps. -/
theorem origin_shift152 (t : Nat) : origin (t+152)=origin t+20 := by
  unfold origin displacement
  omega

/-- A later original origin+3 premise gives room23 at each retained row. -/
theorem indexed_origin_room152 (start N K q n : Nat)
    (ho : ∀ j, j≤N → origin (start+j)+3≤K)
    (hwindow : q+n+4+152≤N) :
    ∀ j, j≤n+4 → origin (start+q+j)+23≤K := by
  intro j hj
  have hfuture := ho (q+j+152) (by omega)
  have htime : start+(q+j+152)=(start+q+j)+152 := by omega
  rw [htime,origin_shift152] at hfuture
  omega

/-- The exact half-open source interval needed by finite monitor adapters.
Its last observed row is included; the following152 rows are not claimed. -/
theorem source_interval_origin_six (start N K q n : Nat)
    (ho : ∀ j, j≤N → origin (start+j)+3≤K)
    (hwindow : q+n+4+152≤N) :
    ∀ u, start+q≤u → u<start+q+n+5 → origin u+6≤K := by
  intro u hlo hhi
  let j := u-(start+q)
  have hj : j≤n+4 := by omega
  have htime : start+q+j=u := by omega
  have hroom := indexed_origin_room152 start N K q n ho hwindow j hj
  rw [htime] at hroom
  omega

/-- Retain the supplied original seed and every accepted path invariant,
while exposing the stronger room only on the explicitly restricted interval. -/
theorem first228_original_saved_six_path_room152_from_seed
    (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation start N K q n : Nat) (hN : 0<N) (hperiod : 6 ∣ N)
    (hK : K+5<(Q 0).length)
    (ho : ∀ j, j≤N → origin (start+j)+3≤K)
    (hu : ∀ j, j<N →
      Fields.column (edge228 Q) (start+j) (K+3)=sixValue rotation (start+j) ∧
      Fields.column (edge228 Q) (start+j) (K+4)=sixValue rotation (start+j))
    (hterminalUniform :
      Fields.column (edge228 Q) (start+N) (K+3)=sixValue rotation (start+N))
    (hw : Fields.column (edge228 Q) (start+N) K=Fields.column (edge228 Q) start K)
    (hz : Fields.column (edge228 Q) (start+N) (K+1)=Fields.column (edge228 Q) start (K+1))
    (hx : Fields.column (edge228 Q) (start+N) (K+2)=Fields.column (edge228 Q) start (K+2))
    (hb : Fields.inlet (edge228 Q) (start+N) K=Fields.inlet (edge228 Q) start K)
    (hwindow : q+n+4+152≤N)
    (initial : SeedId)
    (hread : codeFive (SavedFourHistoryTables.D.seed initial).word=
      observedFive (edge228 Q) rotation (start+q) K)
    (hshape : SavedFourHistoryTables.D.four
        (SavedFourHistoryTables.D.seed initial).target=
      (SavedFourHistoryTables.D.seed initial).word.suffix) :
    (∀ u, start+q≤u → u<start+q+n+5 → origin u+6≤K) ∧
    ∃ path : Nat → SeedId,
      path 0=initial ∧
      (∀ i, i≤n →
        codeFive (SavedFourHistoryTables.D.seed (path i)).word=
          observedFive (edge228 Q) rotation (start+q+i) K) ∧
      (∀ i, i≤n →
        SavedFourHistoryTables.D.four (SavedFourHistoryTables.D.seed (path i)).target=
          (SavedFourHistoryTables.D.seed (path i)).word.suffix) ∧
      (∀ i, i<n →
        path (i+1) ∈ SavedSixSuccessorTables.S.outgoing (path i) ∧
        (SavedFourHistoryTables.D.seed (path (i+1))).source=
          (SavedFourHistoryTables.D.seed (path i)).target) := by
  refine ⟨source_interval_origin_six start N K q n ho hwindow,?_⟩
  exact First228OriginalSavedSixPath.first228_original_saved_six_path_from_seed
    Q hQ rotation start N K q n hN hperiod hK ho hu hterminalUniform
    hw hz hx hb (by omega) initial hread hshape

/-- Concrete original-five entry supplies the same finite SavedSix path.
The full return premises stay unchanged; the claimed path stops before
the explicitly excluded terminal152 interval. -/
theorem first228_visible_return_original_saved_six_path_room152
    (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation start N K q n : Nat) (hN : 0<N) (hperiod : 6 ∣ N)
    (hK : K+5<(Q 0).length)
    (ho : ∀ j, j≤N → origin (start+j)+3≤K)
    (hu : ∀ j, j<N →
      Fields.column (edge228 Q) (start+j) (K+3)=sixValue rotation (start+j) ∧
      Fields.column (edge228 Q) (start+j) (K+4)=sixValue rotation (start+j))
    (hterminalUniform :
      Fields.column (edge228 Q) (start+N) (K+3)=sixValue rotation (start+N))
    (hw : Fields.column (edge228 Q) (start+N) K=Fields.column (edge228 Q) start K)
    (hz : Fields.column (edge228 Q) (start+N) (K+1)=Fields.column (edge228 Q) start (K+1))
    (hx : Fields.column (edge228 Q) (start+N) (K+2)=Fields.column (edge228 Q) start (K+2))
    (hb : Fields.inlet (edge228 Q) (start+N) K=Fields.inlet (edge228 Q) start K)
    (hwindow : q+n+4+152≤N) :
    (∀ u, start+q≤u → u<start+q+n+5 → origin u+6≤K) ∧
    ∃ path : Nat → SeedId,
      (∀ i, i≤n →
        codeFive (SavedFourHistoryTables.D.seed (path i)).word=
          observedFive (edge228 Q) rotation (start+q+i) K) ∧
      (∀ i, i≤n →
        SavedFourHistoryTables.D.four (SavedFourHistoryTables.D.seed (path i)).target=
          (SavedFourHistoryTables.D.seed (path i)).word.suffix) ∧
      (∀ i, i<n →
        path (i+1) ∈ SavedSixSuccessorTables.S.outgoing (path i) ∧
        (SavedFourHistoryTables.D.seed (path (i+1))).source=
          (SavedFourHistoryTables.D.seed (path i)).target) := by
  refine ⟨source_interval_origin_six start N K q n ho hwindow,?_⟩
  exact First228OriginalSavedSixPath.first228_visible_return_original_saved_six_path
    Q hQ rotation start N K q n hN hperiod hK ho hu hterminalUniform
    hw hz hx hb (by omega)

#print axioms origin_shift152
#print axioms indexed_origin_room152
#print axioms source_interval_origin_six
#print axioms first228_original_saved_six_path_room152_from_seed
#print axioms first228_visible_return_original_saved_six_path_room152

end UniformSixRelaxationProbe.First228OriginalSavedSixInterior
