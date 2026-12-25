import P196.UniformSixRelaxationProbe.First228FourHistoryEntry
import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate
import P196.UniformSixRelaxationProbe.SavedFourSeedLift

/-!
Concrete first-five entry using the ORIGINAL finite data.

The four-history certificate and sparse original-arrow certificate are
imported as theorems. The conclusion names an original SeedId whose five
bounded core IDs have exactly the actual normalized observations.
No table injectivity, SeedId membership, local-filter premise, or finite
certificate is added as a hypothesis.

The SAME physical width, origin margins, two uniform source columns,
terminal uniform source column, and actual four-readout return remain
explicit. This does not construct First228, prove original196 entry,
certify the first monitor transitions, or provide a six-row arrow.
All imported new certificates require their own native acceptance.
-/
namespace UniformSixRelaxationProbe.First228OriginalSavedFiveEntry

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle
open SavedFiveHistorySeedCoverage
open FiniteNormalizedFourHistoryEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The original saved-five identifier is derived from the actual window. -/
theorem first228_visible_return_original_saved_five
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
    (hq : q+4≤N) :
    ∃ s : SeedId,
      codeFive (SavedFourHistoryTables.D.seed s).word =
        observedFive (edge228 Q) rotation (start+q) K ∧
      SavedFourHistoryTables.D.four (SavedFourHistoryTables.D.seed s).source =
        (SavedFourHistoryTables.D.seed s).word.prefix ∧
      SavedFourHistoryTables.D.four (SavedFourHistoryTables.D.seed s).target =
        (SavedFourHistoryTables.D.seed s).word.suffix ∧
      (SavedFourHistoryTables.D.seed s).target.val ∈
        SavedFourHistoryTables.D.fourOutgoing (SavedFourHistoryTables.D.seed s).source := by
  obtain ⟨w, hread, hretained⟩ :=
    First228FourHistoryEntry.first228_four_visible_return_retained_edge
      SavedFourHistoryTables.D SavedFourHistoryCertificate.certificate
      Q hQ rotation start N K q hN hperiod hK ho hu hterminalUniform hw hz hx hb hq
  obtain ⟨s, hword, hprefix, hsuffix, harrow⟩ :=
    SavedFourSeedLift.retained_edge_has_saved_five w hretained
  refine ⟨s, ?_, ?_, ?_, harrow⟩
  · simpa only [hword] using hread
  · simpa only [hword] using hprefix
  · simpa only [hword] using hsuffix

#print axioms first228_visible_return_original_saved_five
end UniformSixRelaxationProbe.First228OriginalSavedFiveEntry
