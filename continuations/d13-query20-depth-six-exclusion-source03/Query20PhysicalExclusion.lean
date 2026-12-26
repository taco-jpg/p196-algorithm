import P196.UniformSixRelaxationProbe.Query20DepthSix

/-! Physical interfaces for the proposed Query20 word exclusion.
All spatial, temporal, even-phase and origin hypotheses are exactly those
of the already accepted EvenSeventeenTwelveLowOneTurn.fields_rules.
Fixed normalization is applied to one shared A/L/H stencil using the
accepted normalized_rules. No hidden periodicity or terminal inlet
hypothesis is introduced. SOURCE ONLY, native verification pending. -/
namespace UniformSixRelaxationProbe.Query20PhysicalExclusion
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
open EvenSeventeenTwelveLowOneTurn (fields_rules normalized_rules)
open Query20DepthSix (stencil_excluded)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem fields_excluded {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : Fields.column E t (c-1)=17)
    (hz1 : Fields.column E (t+1) (c-1)=8)
    (hz2 : Fields.column E (t+2) (c-1)=17)
    (hz3 : Fields.column E (t+3) (c-1)=8)
    (hz4 : Fields.column E (t+4) (c-1)=17)
    (hz5 : Fields.column E (t+5) (c-1)=12)
    (hz6 : Fields.column E (t+6) (c-1)=5)
    (hz7 : Fields.column E (t+7) (c-1)=9)
    (hz8 : Fields.column E (t+8) (c-1)=0)
    (hz9 : Fields.column E (t+9) (c-1)=0)
    (hz10 : Fields.column E (t+10) (c-1)=0)
    (hz11 : Fields.column E (t+11) (c-1)=8)
    (hlow0 : Fields.inlet E t (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
    (hlow3 : Fields.inlet E (t+3) (c-1)=0)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=1)
    (hlow7 : Fields.inlet E (t+7) (c-1)=1)
    (hlow8 : Fields.inlet E (t+8) (c-1)=0)
    (hlow9 : Fields.inlet E (t+9) (c-1)=0)
    (hlow10 : Fields.inlet E (t+10) (c-1)=0) : False := by
  exact stencil_excluded
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (fields_rules E h t c ht hc heven ho)
    ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7⟩
    ⟨hlow0,hlow1,hlow2,hlow3,hlow4,hlow5,hlow6⟩
    ⟨hz8,hz9,hz10,hz11⟩
    ⟨hlow7,hlow8,hlow9,hlow10⟩

theorem first228_excluded
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=17)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=8)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=17)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=8)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=17)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=12)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=5)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=9)
    (hz8 : SpatialFourRigidity.column Q (t+8) (c-1)=0)
    (hz9 : SpatialFourRigidity.column Q (t+9) (c-1)=0)
    (hz10 : SpatialFourRigidity.column Q (t+10) (c-1)=0)
    (hz11 : SpatialFourRigidity.column Q (t+11) (c-1)=8)
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=0)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=1)
    (hlow7 : Fields.inlet (edge228 Q) (t+7) (c-1)=1)
    (hlow8 : Fields.inlet (edge228 Q) (t+8) (c-1)=0)
    (hlow9 : Fields.inlet (edge228 Q) (t+9) (c-1)=0)
    (hlow10 : Fields.inlet (edge228 Q) (t+10) (c-1)=0) : False := by
  exact fields_excluded
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+11)) t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6 hlow7 hlow8 hlow9 hlow10

theorem fields_normalized_excluded {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : normalizeCoefficient rotation (Fields.column E t (c-1))=17)
    (hz1 : normalizeCoefficient rotation (Fields.column E (t+1) (c-1))=8)
    (hz2 : normalizeCoefficient rotation (Fields.column E (t+2) (c-1))=17)
    (hz3 : normalizeCoefficient rotation (Fields.column E (t+3) (c-1))=8)
    (hz4 : normalizeCoefficient rotation (Fields.column E (t+4) (c-1))=17)
    (hz5 : normalizeCoefficient rotation (Fields.column E (t+5) (c-1))=12)
    (hz6 : normalizeCoefficient rotation (Fields.column E (t+6) (c-1))=5)
    (hz7 : normalizeCoefficient rotation (Fields.column E (t+7) (c-1))=9)
    (hz8 : normalizeCoefficient rotation (Fields.column E (t+8) (c-1))=0)
    (hz9 : normalizeCoefficient rotation (Fields.column E (t+9) (c-1))=0)
    (hz10 : normalizeCoefficient rotation (Fields.column E (t+10) (c-1))=0)
    (hz11 : normalizeCoefficient rotation (Fields.column E (t+11) (c-1))=8)
    (hlow0 : normalizeInlet rotation (Fields.inlet E t (c-1))=0)
    (hlow1 : normalizeInlet rotation (Fields.inlet E (t+1) (c-1))=1)
    (hlow2 : normalizeInlet rotation (Fields.inlet E (t+2) (c-1))=0)
    (hlow3 : normalizeInlet rotation (Fields.inlet E (t+3) (c-1))=0)
    (hlow4 : normalizeInlet rotation (Fields.inlet E (t+4) (c-1))=0)
    (hlow5 : normalizeInlet rotation (Fields.inlet E (t+5) (c-1))=0)
    (hlow6 : normalizeInlet rotation (Fields.inlet E (t+6) (c-1))=1)
    (hlow7 : normalizeInlet rotation (Fields.inlet E (t+7) (c-1))=1)
    (hlow8 : normalizeInlet rotation (Fields.inlet E (t+8) (c-1))=0)
    (hlow9 : normalizeInlet rotation (Fields.inlet E (t+9) (c-1))=0)
    (hlow10 : normalizeInlet rotation (Fields.inlet E (t+10) (c-1))=0) : False := by
  have rr := normalized_rules
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (fields_rules E h t c ht hc heven ho) rotation
  exact stencil_excluded _ _ _ rr
    ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7⟩
    ⟨hlow0,hlow1,hlow2,hlow3,hlow4,hlow5,hlow6⟩
    ⟨hz8,hz9,hz10,hz11⟩
    ⟨hlow7,hlow8,hlow9,hlow10⟩

theorem first228_normalized_excluded
    (Q : Nat → List Nat) (h : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : normalizeCoefficient rotation (SpatialFourRigidity.column Q t (c-1))=17)
    (hz1 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+1) (c-1))=8)
    (hz2 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+2) (c-1))=17)
    (hz3 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+3) (c-1))=8)
    (hz4 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+4) (c-1))=17)
    (hz5 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+5) (c-1))=12)
    (hz6 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+6) (c-1))=5)
    (hz7 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+7) (c-1))=9)
    (hz8 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+8) (c-1))=0)
    (hz9 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+9) (c-1))=0)
    (hz10 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+10) (c-1))=0)
    (hz11 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+11) (c-1))=8)
    (hlow0 : normalizeInlet rotation (Fields.inlet (edge228 Q) t (c-1))=0)
    (hlow1 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+1) (c-1))=1)
    (hlow2 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+2) (c-1))=0)
    (hlow3 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+3) (c-1))=0)
    (hlow4 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+4) (c-1))=0)
    (hlow5 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+5) (c-1))=0)
    (hlow6 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+6) (c-1))=1)
    (hlow7 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+7) (c-1))=1)
    (hlow8 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+8) (c-1))=0)
    (hlow9 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+9) (c-1))=0)
    (hlow10 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+10) (c-1))=0) : False := by
  exact fields_normalized_excluded
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+11)) rotation t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6 hlow7 hlow8 hlow9 hlow10

end UniformSixRelaxationProbe.Query20PhysicalExclusion
