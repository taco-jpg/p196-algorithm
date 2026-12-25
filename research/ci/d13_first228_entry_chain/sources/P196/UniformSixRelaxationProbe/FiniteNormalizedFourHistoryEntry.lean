import P196.UniformSixRelaxationProbe.SavedFiveHistorySeedCoverage
import P196.UniformSixRelaxationProbe.FiniteNormalizedSavedCoreWindow
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts

/-!
The EARLIER, conditional physical-entry component for the ORIGINAL
2314 four-history IDs and their supported retained arrows.

The finite table contract below is separate from SeedId, FiveCoverageRow
and SeedShapeRow. It scans only the supplied saved159 successor lists.
It requires four-history coverage, the original support-catalog coverage
and negative proofs, and exact retained-arrow coverage. No concrete
table certificate is asserted or evaluated by this source.

Local filters are also expressed on ordinary normalized codes, without
assuming those codes already have dense or retained IDs. Their pullback
along coreId is definitionally the unchanged original NecessaryFilters.

The physical endpoint reuses the finite uniform-tail/four-visible-return
saved walk. Its local-filter premise remains explicit. In particular,
arbitrary finite Fields.Laws does not imply saved159 entry, and genuine
First228 does not silently discharge the odd-rotation normalized masks.
No terminal source law, hidden period, SCC trimming, or initial monitor
admissibility is inferred. The closing row may equal T.
-/
namespace UniformSixRelaxationProbe.FiniteNormalizedFourHistoryEntry

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryClockComplement
open SavedFiveHistorySeedCoverage
open FiniteNormalizedComputedEdges (observedCode)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Code-level copies of exactly the original named filters. Unlike Base,
these arguments do not encode an assumption of saved-core membership. -/
namespace Codes

abbrev Base := Nat
abbrev Column := Fin 3

structure Four where
  a : Base
  b : Base
  c : Base
  d : Base
deriving DecidableEq

structure Five where
  a : Base
  b : Base
  c : Base
  d : Base
  e : Base
deriving DecidableEq

def Five.prefix (w : Five) : Four := ⟨w.a,w.b,w.c,w.d⟩
def Five.suffix (w : Five) : Four := ⟨w.b,w.c,w.d,w.e⟩
def phase (i : Base) : Phase := phaseOf i
def vertex (i : Base) : Vertex := vertexOf i
def value (i : Base) (c : Column) : Nat :=
  if c.val=0 then (vertex i).w else if c.val=1 then (vertex i).z
  else (vertex i).x
def low (i : Base) (c : Column) : Nat :=
  if c.val=0 then (vertex i).b else if c.val=1 then lowZ (vertex i)
  else lowX (vertex i)
def high (i : Base) (c : Column) : Nat :=
  if c.val=0 then highW (phase i) (vertex i)
  else if c.val=1 then highZ (phase i) (vertex i)
  else highX (phase i) (vertex i)
def right (i : Base) (c : Column) : Nat :=
  if c.val=0 then (vertex i).z else if c.val=1 then (vertex i).x
  else uniform (phase i).val

/-- The original odd-three condition, at its own stored phase. -/
def OddThree (a b c : Base) : Prop :=
  (phase a).val%2=1 →
    ∀ k : Column, Turns (value a k) (value b k) (value c k)

/-- Both original four-row even filters. -/
def EvenFour (w : Four) : Prop :=
  (phase w.a).val%2=0 → ∀ k : Column,
    EvenNineInterval (value w.a k) (value w.b k) (value w.c k)
      (value w.d k) (right w.a k) (right w.b k) ∧
    IntervalProductTwelveCycle.SmallJump (value w.a k) (value w.b k) (value w.c k)
      (value w.d k) (right w.b k)

def OriginalFour (w : Four) : Prop :=
  OddThree w.a w.b w.c ∧ OddThree w.b w.c w.d ∧ EvenFour w

def OddFive (w : Five) : Prop :=
  (phase w.a).val%2=1 → ∀ k : Column,
    FourStepTurns (value w.a k) (value w.b k) (value w.c k)
      (value w.d k) (value w.e k)

/-- Prefix/suffix four checks cover every contained three/four window;
the only additional original check is the five-row odd condition. -/
def OriginalFive (w : Five) : Prop :=
  OriginalFour w.prefix ∧ OriginalFour w.suffix ∧ OddFive w

def OuterFive (w : Five) : Prop :=
  (phase w.a).val%2=0 → ∀ k : Column,
    IntervalProductTwelveCycle.OuterFourSix (value w.a k) (value w.b k) (value w.c k)
      (value w.d k) (value w.e k)

def NoNinePair (a b : Base) : Prop :=
  (phase a).val%2=0 → ∀ k : Column,
    IntervalProductTwelveCycle.NoNineSeed (value a k) (value b k)
      (low a k) (low b k) (high a k) (high b k)

def NoSmallJumpTriple (a b c : Base) : Prop :=
  (phase a).val%2=0 → ∀ k : Column,
    IntervalProductTwelveCycle.NoSmallJumpSeed (value a k) (value b k) (value c k) (right b k)

/-- Exact hidden_growth output on a contained three-row window.
No fictitious fourth coefficient is inserted into this predicate. -/
def ZeroGrowth (a b : Base) (l0 l1 l2 : Nat) (k : Column) : Prop :=
  value a k≤8 → value b k≤8 → l0=0 → l1=0 → l2=0 →
    value a k≤value b k ∧ value b k≤value a k+4

def GrowthTriple (a b c : Base) : Prop :=
  (phase a).val%2=0 → ∀ k : Column,
    ZeroGrowth a b (low a k) (low b k) (low c k) k

def EnvelopeFour (w : Four) : Prop :=
  (phase w.a).val%2=0 → ∀ k : Column,
    IntervalProductTwelveCycle.ZeroEnvelope (value w.a k) (value w.b k)
      (value w.c k) (value w.d k)
      (low w.a k) (low w.b k) (low w.c k)

/-- Exactly the node-local arithmetic masks retained before support. -/
def StrongFour (w : Four) : Prop :=
  NoNinePair w.a w.b ∧ NoNinePair w.b w.c ∧ NoNinePair w.c w.d ∧
  NoSmallJumpTriple w.a w.b w.c ∧ NoSmallJumpTriple w.b w.c w.d ∧
  GrowthTriple w.a w.b w.c ∧ GrowthTriple w.b w.c w.d ∧ EnvelopeFour w

structure Ports where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  l0 : Nat
  l1 : Nat
  l2 : Nat
  h0 : Nat
  h1 : Nat
  h2 : Nat
deriving DecidableEq

def ports (w : Four) (k : Column) : Ports :=
  ⟨value w.a k,value w.b k,value w.c k,value w.d k,
   low w.a k,low w.b k,low w.c k,
   high w.a k,high w.b k,high w.c k⟩

def SupportedPorts (p : Ports) : Prop :=
  SharedPredecessorWindow.Supported p.a0 p.a1 p.a2 p.a3
    p.l0 p.l1 p.l2 p.h0 p.h1 p.h2

def FourSupport (w : Four) : Prop :=
  (phase w.a).val%2=0 → ∀ k : Column, SupportedPorts (ports w k)

/-- Every original mask on every contained window. No later eight/six
row predicate is silently added to the first five observations. -/
def NecessaryFilters (w : Five) : Prop :=
  OriginalFive w ∧ OuterFive w ∧
  StrongFour w.prefix ∧ StrongFour w.suffix ∧
  FourSupport w.prefix ∧ FourSupport w.suffix


end Codes

def codeFour (w : Four) : Codes.Four :=
  ⟨coreId w.a,coreId w.b,coreId w.c,coreId w.d⟩

def codeFive (w : Five) : Codes.Five :=
  ⟨coreId w.a,coreId w.b,coreId w.c,coreId w.d,coreId w.e⟩

/-- No arithmetic filter, port orientation or phase is changed by this
code-level presentation. This proof is only definitional reduction. -/
theorem necessary_filters_iff_code (w : Five) :
    NecessaryFilters w ↔ Codes.NecessaryFilters (codeFive w) := by
  rfl

def observedFive (E : Nat → MWEdge) (rotation t K : Nat) : Codes.Five :=
  ⟨observedCode E rotation t K,observedCode E rotation (t+1) K,
   observedCode E rotation (t+2) K,observedCode E rotation (t+3) K,
   observedCode E rotation (t+4) K⟩

/-- This premise names the exact old local predicates on the SAME actual
normalized observations; it contains no dense-ID or history-membership
existential. Its First228-specific necessities remain separate work. -/
def NormalizedNecessaryFilters (E : Nat → MWEdge) (rotation t K : Nat) : Prop :=
  Codes.NecessaryFilters (observedFive E rotation t K)

/-- Source-row interpretation of the normalized code. The actual source
coefficient/inlet is retained for even rotations and complemented for
odd rotations, while the absolute update parity is unchanged. -/
theorem fields_observed_code_ports {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t K : Nat)
    (ht : t<T) (hK : K+5<M) (ho : origin t+1≤K) :
    FiniteEncodedEightWordMonitors.readPhase (observedCode E rotation t K)%2=t%2 ∧
      ∀ d : Fin 3,
        FiniteEncodedEightWordMonitors.readColumn (observedCode E rotation t K) d=
          FiniteNormalizedFieldReadouts.normalizeCoefficient rotation
            (Fields.column E t (K+d.val)) ∧
        FiniteEncodedEightWordMonitors.readLow (observedCode E rotation t K) d=
          FiniteNormalizedFieldReadouts.normalizeInlet rotation
            (Fields.inlet E t (K+d.val)) := by
  have he : FiniteNormalizedFieldReadouts.normalizedEncodedRow E rotation t K=
      observedCode E rotation t K :=
    FiniteNormalizedFieldReadouts.fields_normalized_code_eq E h rotation t K ht hK ho
  have hp := FiniteNormalizedFieldReadouts.fields_normalized_ports
    E h rotation t K ht hK ho
  rw [he] at hp
  exact hp

/-- Search only one supplied original outgoing row. The target must be an
original HistoryId with exactly the required overlapping four-row word. -/
def ArrowMatches (D : Tables) (u : HistoryId) (w : Five) : Bool :=
  (D.fourOutgoing u).any fun v =>
    if hv : v<2314 then decide (D.four ⟨v,hv⟩=w.suffix) else false

/-- A sparse, independently checkable retained-four-arrow coverage row.
Only CachedFilters is decided; existential predecessor support is not
searched here. Negative catalog flags need their separate proof below. -/
def FourArrowCoverageRow (D : Tables) (u : HistoryId) : Prop :=
  (baseSuccessors (D.four u).d).all (fun e =>
    if CachedFilters D (extend (D.four u) e)
    then ArrowMatches D u (extend (D.four u) e) else true)=true

structure FourCertificate (D : Tables) : Prop where
  fourCoverage : ∀ a : Base, FourCoverageRow D a
  catalogNegative : ∀ i : CaseId, CatalogNegativeRow D i
  catalogCoverage : ∀ i : HistoryId, CatalogCoverageRow D i
  arrowCoverage : ∀ u : HistoryId, FourArrowCoverageRow D u

/-- Both original IDs and the exact supplied supported-parent arrow. The
equalities also determine the two original base159 four-history codes. -/
def RetainedFourEdge (D : Tables) (w : Five) : Prop :=
  ∃ u v : HistoryId,
    D.four u=w.prefix ∧ D.four v=w.suffix ∧
      v.val ∈ D.fourOutgoing u

private theorem arrow_matches_edge (D : Tables) (u : HistoryId) (w : Five)
    (h : ArrowMatches D u w=true) :
    ∃ v : HistoryId, D.four v=w.suffix ∧ v.val ∈ D.fourOutgoing u := by
  unfold ArrowMatches at h
  rcases List.any_eq_true.mp h with ⟨v,hmem,hm⟩
  by_cases hv : v<2314
  · rw [dif_pos hv] at hm
    exact ⟨⟨v,hv⟩,of_decide_eq_true hm,hmem⟩
  · rw [dif_neg hv] at hm
    cases hm

/-- The finite earlier-half implication. No five-history seed coverage or
seed-shape certificate is used, and no source/target history is assumed. -/
theorem retained_four_edge_of_filters (D : Tables) (cert : FourCertificate D)
    (w : Five) (walk : BaseWalkFive w) (filters : NecessaryFilters w) :
    RetainedFourEdge D w := by
  rcases walk with ⟨hab,hbc,hcd,hde⟩
  rcases filters with ⟨ho,houter,hs0,hs1,hp0,hp1⟩
  obtain ⟨u,hu⟩ := four_present_of_walk D cert.fourCoverage w.prefix
    ⟨hab,hbc,hcd⟩ ho.1
  obtain ⟨v,hv⟩ := four_present_of_walk D cert.fourCoverage w.suffix
    ⟨hbc,hcd,hde⟩ ho.2.1
  have hc : CachedFilters D w := by
    refine ⟨ho,houter,hs0,hs1,?_,?_⟩
    · rw [← hu]
      apply support_implies_cached D cert.catalogNegative cert.catalogCoverage u
      rw [hu]
      exact hp0
    · rw [← hv]
      apply support_implies_cached D cert.catalogNegative cert.catalogCoverage v
      rw [hv]
      exact hp1
  have he : w.e ∈ baseSuccessors (D.four u).d := by
    apply (mem_baseSuccessors (D.four u).d w.e).2
    rw [hu]
    exact hde
  have hh := List.all_eq_true.mp (cert.arrowCoverage u) w.e he
  have hext : extend (D.four u) w.e=w := by
    rw [hu]
    cases w
    rfl
  change (if CachedFilters D (extend (D.four u) w.e)
    then ArrowMatches D u (extend (D.four u) w.e) else true)=true at hh
  rw [hext,if_pos hc] at hh
  obtain ⟨v',hv',hedge⟩ := arrow_matches_edge D u w hh
  exact ⟨u,v',hu,hv',hedge⟩

/-- Transport from normalized code filters does not assume that the
underlying physical stream already belongs to a retained history. -/
theorem retained_four_edge_of_code_filters (D : Tables) (cert : FourCertificate D)
    (w : Five) (walk : BaseWalkFive w) (r : Codes.Five)
    (hcode : codeFive w=r) (filters : Codes.NecessaryFilters r) :
    RetainedFourEdge D w := by
  apply retained_four_edge_of_filters D cert w walk
  apply (necessary_filters_iff_code w).2
  rw [hcode]
  exact filters

/-- Exact finite physical entry, conditional on the independently stated
original local necessities and the finite original-table certificate.
The four observed returns supply saved-core membership through the
accepted finite-window result; they are not a hidden-period assumption. -/
theorem fields_four_visible_return_supported_edge {M T : Nat}
    (D : Tables) (cert : FourCertificate D)
    (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (rotation start N K q : Nat) (hN : 0<N) (hperiod : 6 ∣ N)
    (htime : start+N≤T) (hK : K+5<M)
    (ho : ∀ j, j<N → origin (start+j)+1≤K)
    (hterminalOrigin : origin (start+N)≤K)
    (hu : ∀ j, j<N →
      Fields.column E (start+j) (K+3)=sixValue rotation (start+j) ∧
      Fields.column E (start+j) (K+4)=sixValue rotation (start+j))
    (hterminalUniform :
      Fields.column E (start+N) (K+3)=sixValue rotation (start+N))
    (hw : Fields.column E (start+N) K=Fields.column E start K)
    (hz : Fields.column E (start+N) (K+1)=Fields.column E start (K+1))
    (hx : Fields.column E (start+N) (K+2)=Fields.column E start (K+2))
    (hb : Fields.inlet E (start+N) K=Fields.inlet E start K)
    (hq : q+4≤N)
    (hfilters : NormalizedNecessaryFilters E rotation (start+q) K) :
    ∃ w : Five,
      codeFive w=observedFive E rotation (start+q) K ∧ RetainedFourEdge D w := by
  obtain ⟨index,hindex,hedge⟩ :=
    FiniteNormalizedSavedCoreWindow.fields_four_visible_return_saved_walk
      E h rotation start N K hN hperiod htime hK ho hterminalOrigin
        hu hterminalUniform hw hz hx hb
  let w : Five :=
    ⟨index ⟨q,by omega⟩,index ⟨q+1,by omega⟩,index ⟨q+2,by omega⟩,
     index ⟨q+3,by omega⟩,index ⟨q+4,by omega⟩⟩
  have ha : coreId w.a=observedCode E rotation (start+q) K :=
    hindex ⟨q,by omega⟩
  have hb1 : coreId w.b=observedCode E rotation (start+q+1) K := by
    simpa only [w,Nat.add_assoc] using hindex ⟨q+1,by omega⟩
  have hc1 : coreId w.c=observedCode E rotation (start+q+2) K := by
    simpa only [w,Nat.add_assoc] using hindex ⟨q+2,by omega⟩
  have hd1 : coreId w.d=observedCode E rotation (start+q+3) K := by
    simpa only [w,Nat.add_assoc] using hindex ⟨q+3,by omega⟩
  have he1 : coreId w.e=observedCode E rotation (start+q+4) K := by
    simpa only [w,Nat.add_assoc] using hindex ⟨q+4,by omega⟩
  have hcodes : codeFive w=observedFive E rotation (start+q) K := by
    unfold codeFive observedFive
    rw [ha,hb1,hc1,hd1,he1]
  have hwalk : BaseWalkFive w := by
    refine ⟨?_,?_,?_,?_⟩
    · exact hedge ⟨q,by omega⟩
    · simpa only [w,Nat.add_assoc] using hedge ⟨q+1,by omega⟩
    · simpa only [w,Nat.add_assoc] using hedge ⟨q+2,by omega⟩
    · simpa only [w,Nat.add_assoc] using hedge ⟨q+3,by omega⟩
  exact ⟨w,hcodes,retained_four_edge_of_code_filters D cert w hwalk
    (observedFive E rotation (start+q) K) hcodes hfilters⟩

/-- Genuine First228 closure, retaining every finite return, uniform-tail
and normalized-filter hypothesis of the Fields endpoint. -/
theorem first228_four_visible_return_supported_edge
    (D : Tables) (cert : FourCertificate D)
    (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation start N K q : Nat) (hN : 0<N) (hperiod : 6 ∣ N)
    (hK : K+5<(Q 0).length)
    (ho : ∀ j, j<N → origin (start+j)+1≤K)
    (hterminalOrigin : origin (start+N)≤K)
    (hu : ∀ j, j<N →
      Fields.column (edge228 Q) (start+j) (K+3)=sixValue rotation (start+j) ∧
      Fields.column (edge228 Q) (start+j) (K+4)=sixValue rotation (start+j))
    (hterminalUniform :
      Fields.column (edge228 Q) (start+N) (K+3)=sixValue rotation (start+N))
    (hw : Fields.column (edge228 Q) (start+N) K=Fields.column (edge228 Q) start K)
    (hz : Fields.column (edge228 Q) (start+N) (K+1)=Fields.column (edge228 Q) start (K+1))
    (hx : Fields.column (edge228 Q) (start+N) (K+2)=Fields.column (edge228 Q) start (K+2))
    (hb : Fields.inlet (edge228 Q) (start+N) K=Fields.inlet (edge228 Q) start K)
    (hq : q+4≤N)
    (hfilters : NormalizedNecessaryFilters (edge228 Q) rotation (start+q) K) :
    ∃ w : Five,
      codeFive w=observedFive (edge228 Q) rotation (start+q) K ∧ RetainedFourEdge D w := by
  exact fields_four_visible_return_supported_edge D cert (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (start+N))
    rotation start N K q hN hperiod (by omega) hK ho hterminalOrigin
      hu hterminalUniform hw hz hx hb hq hfilters

#print axioms necessary_filters_iff_code
#print axioms fields_observed_code_ports
#print axioms retained_four_edge_of_filters
#print axioms retained_four_edge_of_code_filters
#print axioms fields_four_visible_return_supported_edge
#print axioms first228_four_visible_return_supported_edge

end UniformSixRelaxationProbe.FiniteNormalizedFourHistoryEntry
