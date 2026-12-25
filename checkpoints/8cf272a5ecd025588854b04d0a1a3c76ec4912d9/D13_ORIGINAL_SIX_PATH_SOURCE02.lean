import P196.UniformSixRelaxationProbe.First228OriginalSavedSixEntry

/-!
One coherent finite path in the ORIGINAL saved-six graph.

The same supplied physical interval determines every observed window.
Successive original SeedIds share the current target and next source
HistoryId. The arbitrary-start theorem retains the supplied initial ID.
The concrete entry theorem obtains that ID from the original-five theorem.
Only the finite prefix q through q+n is asserted, with q+n+4 <= N.
No closing SeedId equality, hidden period, First228 witness, or original196
entry is inferred. The imported concrete certificates require acceptance.
-/
namespace UniformSixRelaxationProbe.First228OriginalSavedSixPath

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

/-- The supplied original seed extends coherently throughout the finite window. -/
theorem first228_original_saved_six_path_from_seed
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
    (hwindow : q+n+4≤N)
    (initial : SeedId)
    (hread : codeFive (SavedFourHistoryTables.D.seed initial).word=
      observedFive (edge228 Q) rotation (start+q) K)
    (hshape : SavedFourHistoryTables.D.four
        (SavedFourHistoryTables.D.seed initial).target=
      (SavedFourHistoryTables.D.seed initial).word.suffix) :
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
  revert hwindow
  induction n with
  | zero =>
    intro _hwindow
    refine ⟨fun _ => initial,rfl,?_,?_,?_⟩
    · intro i hi
      have hi0 : i=0 := by omega
      subst i
      simpa only [Nat.add_zero] using hread
    · intro i _hi
      exact hshape
    · intro i hi
      omega
  | succ n ih =>
    intro hwindow
    obtain ⟨path,hfirst,hrows,hshapes,harrows⟩ := ih (by omega)
    have currentRead :
        codeFive (SavedFourHistoryTables.D.seed (path n)).word=
          observedFive (edge228 Q) rotation (start+(q+n)) K := by
      simpa only [Nat.add_assoc] using hrows n (Nat.le_refl n)
    obtain ⟨next,hout,hnext,hsource,hnextShape⟩ :=
      First228OriginalSavedSixEntry.first228_original_saved_six_successor
        Q hQ rotation start N K (q+n) hN hperiod hK ho hu
        hterminalUniform hw hz hx hb (by omega)
        (path n) currentRead (hshapes n (Nat.le_refl n))
    have nextRead :
        codeFive (SavedFourHistoryTables.D.seed next).word=
          observedFive (edge228 Q) rotation (start+q+(n+1)) K := by
      simpa only [Nat.add_assoc] using hnext
    have hn : ¬ n+1≤n := by omega
    let extended : Nat → SeedId := fun i => if i≤n then path i else next
    refine ⟨extended,?_,?_,?_,?_⟩
    · change (if (0 : Nat)≤n then path 0 else next)=initial
      rw [if_pos (Nat.zero_le n)]
      exact hfirst
    · intro i hi
      by_cases hin : i≤n
      · simpa only [extended,if_pos hin] using hrows i hin
      · have hiLast : i=n+1 := by omega
        subst i
        simpa only [extended,if_neg hn] using nextRead
    · intro i hi
      by_cases hin : i≤n
      · simpa only [extended,if_pos hin] using hshapes i hin
      · have hiLast : i=n+1 := by omega
        subst i
        simpa only [extended,if_neg hn] using hnextShape
    · intro i hi
      by_cases hin : i<n
      · have hsourceIndex : i≤n := by omega
        have htargetIndex : i+1≤n := by omega
        simpa only [extended,if_pos hsourceIndex,if_pos htargetIndex] using
          harrows i hin
      · have hiLast : i=n := by omega
        subst i
        simpa only [extended,if_pos (Nat.le_refl n),if_neg hn] using
          And.intro hout hsource

/-- Original-five entry and coherent successors yield one entire finite path. -/
theorem first228_visible_return_original_saved_six_path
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
        codeFive (SavedFourHistoryTables.D.seed (path i)).word=
          observedFive (edge228 Q) rotation (start+q+i) K) ∧
      (∀ i, i≤n →
        SavedFourHistoryTables.D.four (SavedFourHistoryTables.D.seed (path i)).target=
          (SavedFourHistoryTables.D.seed (path i)).word.suffix) ∧
      (∀ i, i<n →
        path (i+1) ∈ SavedSixSuccessorTables.S.outgoing (path i) ∧
        (SavedFourHistoryTables.D.seed (path (i+1))).source=
          (SavedFourHistoryTables.D.seed (path i)).target) := by
  obtain ⟨initial,hread,_hprefix,hshape,_harrow⟩ :=
    First228OriginalSavedFiveEntry.first228_visible_return_original_saved_five
      Q hQ rotation start N K q hN hperiod hK ho hu hterminalUniform
      hw hz hx hb (by omega)
  obtain ⟨path,_hfirst,hrows,hshapes,harrows⟩ :=
    first228_original_saved_six_path_from_seed
      Q hQ rotation start N K q n hN hperiod hK ho hu hterminalUniform
      hw hz hx hb hwindow initial hread hshape
  exact ⟨path,hrows,hshapes,harrows⟩

#print axioms first228_original_saved_six_path_from_seed
#print axioms first228_visible_return_original_saved_six_path
end UniformSixRelaxationProbe.First228OriginalSavedSixPath
