import P196.UniformSixRelaxationProbe.First228OriginalSavedSixPath
import P196.UniformSixRelaxationProbe.FiniteSavedCoreIndexAlignment

/-!
Recover both exact history shapes on one already supplied saved-six path.
The existing path and its SAME physical observations are reused.
No inherited monitor Entry, closing seed equality, physical realization,
or original196 attachment is asserted.
-/
namespace UniformSixRelaxationProbe.First228OriginalSavedSixPathShapes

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

private theorem observed_five_overlap
    (E : Nat → MWEdge) (rotation t K : Nat) :
    (observedFive E rotation t K).suffix =
      (observedFive E rotation (t+1) K).prefix := by
  simp only [observedFive, Codes.Five.suffix, Codes.Five.prefix, Nat.add_assoc]

/-- Code readouts identify the exact overlapping saved indices. -/
theorem word_overlap_of_code_readouts
    (E : Nat → MWEdge) (rotation t K : Nat) (u v : Five)
    (hu : codeFive u = observedFive E rotation t K)
    (hv : codeFive v = observedFive E rotation (t+1) K) :
    u.suffix = v.prefix := by
  apply FiniteSavedCoreIndexAlignment.codeFour_injective
  change (codeFive u).suffix = (codeFive v).prefix
  rw [hu, hv]
  exact observed_five_overlap E rotation t K

/-- Target shapes and exact joins propagate the supplied initial prefix shape. -/
theorem source_shapes_of_supplied_path
    (E : Nat → MWEdge) (rotation t K n : Nat) (path : Nat → SeedId)
    (hread : ∀ i, i≤n →
      codeFive (SavedFourHistoryTables.D.seed (path i)).word =
        observedFive E rotation (t+i) K)
    (hinitial : SavedFourHistoryTables.D.four
      (SavedFourHistoryTables.D.seed (path 0)).source =
        (SavedFourHistoryTables.D.seed (path 0)).word.prefix)
    (htarget : ∀ i, i≤n →
      SavedFourHistoryTables.D.four (SavedFourHistoryTables.D.seed (path i)).target =
        (SavedFourHistoryTables.D.seed (path i)).word.suffix)
    (hjoin : ∀ i, i<n →
      (SavedFourHistoryTables.D.seed (path (i+1))).source =
        (SavedFourHistoryTables.D.seed (path i)).target) :
    ∀ i, i≤n →
      SavedFourHistoryTables.D.four (SavedFourHistoryTables.D.seed (path i)).source =
        (SavedFourHistoryTables.D.seed (path i)).word.prefix := by
  intro i hi
  cases i with
  | zero => exact hinitial
  | succ j =>
    have hj : j<n := by omega
    have hnext :
        codeFive (SavedFourHistoryTables.D.seed (path (j+1))).word =
          observedFive E rotation ((t+j)+1) K := by
      simpa only [Nat.add_assoc] using hread (j+1) hi
    have hoverlap :=
      word_overlap_of_code_readouts E rotation (t+j) K
        (SavedFourHistoryTables.D.seed (path j)).word
        (SavedFourHistoryTables.D.seed (path (j+1))).word
        (hread j (by omega)) hnext
    calc
      SavedFourHistoryTables.D.four
          (SavedFourHistoryTables.D.seed (path (Nat.succ j))).source =
          SavedFourHistoryTables.D.four
            (SavedFourHistoryTables.D.seed (path j)).target :=
        congrArg SavedFourHistoryTables.D.four (hjoin j hj)
      _ = (SavedFourHistoryTables.D.seed (path j)).word.suffix :=
        htarget j (by omega)
      _ = (SavedFourHistoryTables.D.seed (path (Nat.succ j))).word.prefix :=
        hoverlap

/-- The original finite path has both source and target shapes at every point. -/
theorem first228_visible_return_original_saved_six_shaped_path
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
    (hwindow : q+n+4≤N) :
    ∃ path : Nat → SeedId,
      (∀ i, i≤n →
        codeFive (SavedFourHistoryTables.D.seed (path i)).word =
          observedFive (edge228 Q) rotation (start+q+i) K) ∧
      (∀ i, i≤n →
        SavedFourHistoryTables.D.four (SavedFourHistoryTables.D.seed (path i)).source =
          (SavedFourHistoryTables.D.seed (path i)).word.prefix ∧
        SavedFourHistoryTables.D.four (SavedFourHistoryTables.D.seed (path i)).target =
          (SavedFourHistoryTables.D.seed (path i)).word.suffix) ∧
      (∀ i, i<n →
        path (i+1) ∈ SavedSixSuccessorTables.S.outgoing (path i) ∧
        (SavedFourHistoryTables.D.seed (path (i+1))).source =
          (SavedFourHistoryTables.D.seed (path i)).target) := by
  obtain ⟨initial,hread,hprefix,hshape,_harrow⟩ :=
    First228OriginalSavedFiveEntry.first228_visible_return_original_saved_five
      Q hQ rotation start N K q hN hperiod hK ho hu hterminalUniform
      hw hz hx hb (by omega)
  obtain ⟨path,hfirst,hrows,hshapes,harrows⟩ :=
    First228OriginalSavedSixPath.first228_original_saved_six_path_from_seed
      Q hQ rotation start N K q n hN hperiod hK ho hu hterminalUniform
      hw hz hx hb hwindow initial hread hshape
  have hinitial : SavedFourHistoryTables.D.four
      (SavedFourHistoryTables.D.seed (path 0)).source =
        (SavedFourHistoryTables.D.seed (path 0)).word.prefix := by
    simpa only [hfirst] using hprefix
  have hprefixes :=
    source_shapes_of_supplied_path (edge228 Q) rotation (start+q) K n path
      hrows hinitial hshapes (fun i hi => (harrows i hi).2)
  refine ⟨path,hrows,?_,harrows⟩
  intro i hi
  exact ⟨hprefixes i hi,hshapes i hi⟩

#print axioms word_overlap_of_code_readouts
#print axioms source_shapes_of_supplied_path
#print axioms first228_visible_return_original_saved_six_shaped_path

end UniformSixRelaxationProbe.First228OriginalSavedSixPathShapes
