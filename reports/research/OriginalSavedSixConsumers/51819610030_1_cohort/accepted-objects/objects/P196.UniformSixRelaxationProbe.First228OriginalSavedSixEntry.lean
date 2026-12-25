import P196.UniformSixRelaxationProbe.First228OriginalSavedFiveEntry
import P196.UniformSixRelaxationProbe.SavedSixSuccessorFromFilters
import P196.UniformSixRelaxationProbe.NormalizedSavedSixPorts
import P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate

/-!
Concrete original saved-six entry and a coherent successor interface.
Every table and finite certificate is imported, never assumed publicly.
The current original target HistoryId is retained as the next source.
The same physical return and uniform-tail hypotheses remain explicit.
No First228 witness, original196 entry or hidden periodicity is asserted.
-/
namespace UniformSixRelaxationProbe.First228OriginalSavedSixEntry
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree StationaryTripleCycle
open StationaryGraphCertificate StationaryTripleRankData
open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage
open FiniteNormalizedFourHistoryEntry
open FiniteNormalizedComputedEdges (observedCode)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem adjacent_of_equal_codes (a b u v : Base)
    (ha : coreId a=coreId u) (hb : coreId b=coreId v)
    (edge : SavedCore159Adjacency.Adjacent u v) :
    SavedCore159Adjacency.Adjacent a b := by
  apply (SavedCore159Adjacency.computed_edge_iff_saved a b).1
  rw [ha,hb]
  exact (SavedCore159Adjacency.computed_edge_iff_saved u v).2 edge

/-- Every matching current original seed has a coherent original successor. -/
theorem first228_original_saved_six_successor
    (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation start N K q : Nat) (hN : 0<N) (hperiod : 6 ∣ N)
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
    (hq : q+5≤N)
    (s : SeedId)
    (hread : codeFive (SavedFourHistoryTables.D.seed s).word=
      observedFive (edge228 Q) rotation (start+q) K)
    (current : SavedFourHistoryTables.D.four (SavedFourHistoryTables.D.seed s).target=
      (SavedFourHistoryTables.D.seed s).word.suffix) :
    ∃ r : SeedId,
      r ∈ SavedSixSuccessorTables.S.outgoing s ∧
      codeFive (SavedFourHistoryTables.D.seed r).word=
        observedFive (edge228 Q) rotation (start+q+1) K ∧
      (SavedFourHistoryTables.D.seed r).source=(SavedFourHistoryTables.D.seed s).target ∧
      SavedFourHistoryTables.D.four (SavedFourHistoryTables.D.seed r).target=
        (SavedFourHistoryTables.D.seed r).word.suffix := by
  let E := edge228 Q
  let w := (SavedFourHistoryTables.D.seed s).word
  have laws : Fields.Laws E (Q 0).length (start+N) :=
    First228Fields.first228_column_laws Q hQ (start+N)
  have sourceOrigin : ∀ j, j<N → origin (start+j)+1≤K := by
    intro j hj
    have hm := ho j (by omega)
    omega
  have terminalOrigin : origin (start+N)≤K := by
    have hm := ho N (by omega)
    omega
  obtain ⟨index,hindex,hedge⟩ :=
    FiniteNormalizedSavedCoreWindow.fields_four_visible_return_saved_walk
      E laws rotation start N K hN hperiod (by omega) hK sourceOrigin
      terminalOrigin hu hterminalUniform hw hz hx hb
  let idx6 : Fin 6 → Base := fun j => index ⟨q+j.val,by have hj := j.isLt; omega⟩
  have indexCode (j : Fin 6) :
      coreId (idx6 j)=observedCode E rotation (start+q+j.val) K := by
    simpa only [idx6,Nat.add_assoc] using
      hindex ⟨q+j.val,by have hj := j.isLt; omega⟩
  have indexEdge (j : Fin 5) :
      SavedCore159Adjacency.Adjacent
        (idx6 ⟨j.val,by have hj := j.isLt; omega⟩)
        (idx6 ⟨j.val+1,by have hj := j.isLt; omega⟩) := by
    simpa only [idx6,Nat.add_assoc] using
      hedge ⟨q+j.val,by have hj := j.isLt; omega⟩
  let a5 := idx6 ⟨5,by decide⟩
  have hlast : coreId a5=observedCode E rotation (start+q+5) K :=
    indexCode ⟨5,by decide⟩
  have hreadw : codeFive w=observedFive E rotation (start+q) K := hread
  have hc1 : coreId w.b=observedCode E rotation (start+q+1) K := by
    simpa only [codeFive,observedFive] using congrArg Codes.Five.b hreadw
  have hc2 : coreId w.c=observedCode E rotation (start+q+2) K := by
    simpa only [codeFive,observedFive] using congrArg Codes.Five.c hreadw
  have hc3 : coreId w.d=observedCode E rotation (start+q+3) K := by
    simpa only [codeFive,observedFive] using congrArg Codes.Five.d hreadw
  have hc4 : coreId w.e=observedCode E rotation (start+q+4) K := by
    simpa only [codeFive,observedFive] using congrArg Codes.Five.e hreadw
  have he1 : coreId w.b=coreId (idx6 ⟨1,by decide⟩) :=
    hc1.trans (indexCode ⟨1,by decide⟩).symm
  have he2 : coreId w.c=coreId (idx6 ⟨2,by decide⟩) :=
    hc2.trans (indexCode ⟨2,by decide⟩).symm
  have he3 : coreId w.d=coreId (idx6 ⟨3,by decide⟩) :=
    hc3.trans (indexCode ⟨3,by decide⟩).symm
  have he4 : coreId w.e=coreId (idx6 ⟨4,by decide⟩) :=
    hc4.trans (indexCode ⟨4,by decide⟩).symm
  have walk : BaseWalkFive (shiftFive w a5) := by
    refine ⟨?_,?_,?_,?_⟩
    · exact adjacent_of_equal_codes _ _ _ _ he1 he2 (indexEdge ⟨1,by decide⟩)
    · exact adjacent_of_equal_codes _ _ _ _ he2 he3 (indexEdge ⟨2,by decide⟩)
    · exact adjacent_of_equal_codes _ _ _ _ he3 he4 (indexEdge ⟨3,by decide⟩)
    · exact adjacent_of_equal_codes _ _ _ _ he4 rfl (indexEdge ⟨4,by decide⟩)
  have shiftedRead : codeFive (shiftFive w a5)=
      observedFive E rotation (start+q+1) K := by
    simp only [codeFive,shiftFive,observedFive,hc1,hc2,hc3,hc4,hlast,Nat.add_assoc]
  have margin (u : Nat) (hlo : start+q≤u) (hhi : u≤start+q+5) :
      origin u+3≤K := by
    have hm := ho (u-start) (by omega)
    have he : start+(u-start)=u := by omega
    simpa only [he] using hm
  have uniformAll (u : Nat) (hlo : start+q≤u) (hhi : u≤start+q+5) :
      Fields.column E u (K+3)=sixValue rotation u := by
    by_cases inside : u<start+N
    · have hh := (hu (u-start) (by omega)).1
      have he : start+(u-start)=u := by omega
      simpa only [he] using hh
    · have he : u=start+N := by omega
      subst u
      exact hterminalUniform
  have filters : NecessaryFilters (shiftFive w a5) := by
    apply (necessary_filters_iff_code (shiftFive w a5)).2
    rw [shiftedRead]
    exact First228NormalizedLocalFilters.first228_normalized_necessary_filters
      Q hQ rotation (start+q+1) K hK
      (fun u hlo hhi => margin u (by omega) (by omega))
      (fun u hlo hhi => uniformAll u (by omega) (by omega))
  have support : SixSupport w a5 :=
    NormalizedSavedSixPorts.first228_original_six_support
      Q hQ rotation (start+q) K hK margin
      (fun u hlo hhi => uniformAll u hlo (by omega)) w a5 hreadw hlast
  obtain ⟨v,hv,harrow⟩ :=
    SavedSixSuccessorFromFilters.retained_four_successor_of_filters
      SavedFourHistoryTables.D SavedFourHistoryCertificate.certificate
      (shiftFive w a5) (SavedFourHistoryTables.D.seed s).target
      current walk filters
  obtain ⟨r,hout,hword,hsource,htarget⟩ :=
    saved_six_of_retained_four_arrow
      SavedFourHistoryTables.D SavedFourSeedLift.liftRows
      SavedFourSeedLift.literal_certificate SavedSixSuccessorTables.S
      SavedSixSuccessorCertificate.certificate s a5 v current hv harrow support
  refine ⟨r,hout,?_,hsource,?_⟩
  · rw [hword]
    exact shiftedRead
  · rw [htarget,hword]
    exact hv

/-- A complete physical window enters one original saved-six arrow. -/
theorem first228_visible_return_original_saved_six
    (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation start N K q : Nat) (hN : 0<N) (hperiod : 6 ∣ N)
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
    (hq : q+5≤N)
    : ∃ s r : SeedId,
      r ∈ SavedSixSuccessorTables.S.outgoing s ∧
      codeFive (SavedFourHistoryTables.D.seed s).word=
        observedFive (edge228 Q) rotation (start+q) K ∧
      codeFive (SavedFourHistoryTables.D.seed r).word=
        observedFive (edge228 Q) rotation (start+q+1) K ∧
      (SavedFourHistoryTables.D.seed r).source=(SavedFourHistoryTables.D.seed s).target := by
  obtain ⟨s,hread,_hprefix,current,_harrow⟩ :=
    First228OriginalSavedFiveEntry.first228_visible_return_original_saved_five
      Q hQ rotation start N K q hN hperiod hK ho hu hterminalUniform hw hz hx hb (by omega)
  obtain ⟨r,hout,hnext,hsource,_hshape⟩ :=
    first228_original_saved_six_successor Q hQ rotation start N K q hN hperiod
      hK ho hu hterminalUniform hw hz hx hb hq s hread current
  exact ⟨s,r,hout,hread,hnext,hsource⟩

#print axioms first228_original_saved_six_successor
#print axioms first228_visible_return_original_saved_six
end UniformSixRelaxationProbe.First228OriginalSavedSixEntry
