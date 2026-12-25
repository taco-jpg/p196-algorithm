import P196.UniformSixRelaxationProbe.SavedCore159Adjacency
import P196.UniformSixRelaxationProbe.IntervalProductTwelveCycle
import Init.Data.List.Attach

/-!
A finite contract for the ORIGINAL saved four-history table and its
2911 saved-arrow/five-history lift. This is not a new graph enumeration.

The exact named necessary filters are explicit. In particular the
NoNineSeed and NoSmallJumpSeed premises are not consequences asserted
here of arbitrary Fields.Laws or odd-normalized observations. Their
original physical uses require genuine First228. ZeroGrowth also keeps
the original third-row-as-source qualification outside this finite
contract: hidden_growth requires t+3 <= T.

FourCoverageRow scans only the supplied saved159 adjacency lists.
FiveCoverageRow scans only each supplied four-history's last outgoing
base row. Heavy predecessor-support negatives are isolated in 894
catalog entries. A positive cached flag is sufficient for coverage;
a negative flag is trusted only through CatalogNegativeRow, whose
conclusion is the ORIGINAL SharedPredecessorWindow.Supported negation.

The concrete arrays and all closed row proofs are separate new targets.
This source claims no actual table certificate, parent Entry, initial
five-transition monitor admissibility, physical realization, or period.
-/
namespace UniformSixRelaxationProbe.SavedFiveHistorySeedCoverage

open StationaryTripleCycle StationaryTripleProjection
open StationaryGraphCertificate StationaryTripleRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev Base := Fin coreCount
abbrev HistoryId := Fin 2314
abbrev SeedId := Fin 2911
abbrev CaseId := Fin 894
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
def extend (r : Four) (e : Base) : Five := ⟨r.a,r.b,r.c,r.d,e⟩

def Five.at (w : Five) (j : Fin 5) : Base :=
  if j.val=0 then w.a else if j.val=1 then w.b
  else if j.val=2 then w.c else if j.val=3 then w.d else w.e

def encodeFour (r : Four) : Nat :=
  ((r.a.val*159+r.b.val)*159+r.c.val)*159+r.d.val

def phase (i : Base) : Phase := phaseOf (coreId i)
def vertex (i : Base) : Vertex := vertexOf (coreId i)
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

instance (p : Ports) : Decidable (SupportedPorts p) := by
  unfold SupportedPorts
  infer_instance

def FourSupport (w : Four) : Prop :=
  (phase w.a).val%2=0 → ∀ k : Column, SupportedPorts (ports w k)

/-- Every original mask on every contained window. No later eight/six
row predicate is silently added to the first five observations. -/
def NecessaryFilters (w : Five) : Prop :=
  OriginalFive w ∧ OuterFive w ∧
  StrongFour w.prefix ∧ StrongFour w.suffix ∧
  FourSupport w.prefix ∧ FourSupport w.suffix

instance (w : Four) : Decidable (OriginalFour w) := by
  unfold OriginalFour OddThree EvenFour IntervalProductTwelveCycle.SmallJump
  infer_instance
instance (w : Five) : Decidable (OriginalFive w) := by
  unfold OriginalFive OddFive
  infer_instance
instance (w : Five) : Decidable (OuterFive w) := by
  unfold OuterFive IntervalProductTwelveCycle.OuterFourSix
  infer_instance
instance (w : Four) : Decidable (StrongFour w) := by
  letI : Decidable (NoNinePair w.a w.b) := by
    unfold NoNinePair IntervalProductTwelveCycle.NoNineSeed
    infer_instance
  letI : Decidable (NoNinePair w.b w.c) := by
    unfold NoNinePair IntervalProductTwelveCycle.NoNineSeed
    infer_instance
  letI : Decidable (NoNinePair w.c w.d) := by
    unfold NoNinePair IntervalProductTwelveCycle.NoNineSeed
    infer_instance
  letI : Decidable (NoSmallJumpTriple w.a w.b w.c) := by
    unfold NoSmallJumpTriple IntervalProductTwelveCycle.NoSmallJumpSeed
    infer_instance
  letI : Decidable (NoSmallJumpTriple w.b w.c w.d) := by
    unfold NoSmallJumpTriple IntervalProductTwelveCycle.NoSmallJumpSeed
    infer_instance
  letI : Decidable (GrowthTriple w.a w.b w.c) := by
    unfold GrowthTriple ZeroGrowth
    infer_instance
  letI : Decidable (GrowthTriple w.b w.c w.d) := by
    unfold GrowthTriple ZeroGrowth
    infer_instance
  letI : Decidable (EnvelopeFour w) := by
    unfold EnvelopeFour IntervalProductTwelveCycle.ZeroEnvelope
    infer_instance
  unfold StrongFour
  infer_instance

/-- Finite existential decisions are constructive. This is the same
bounded-natural interface used by the accepted support definition. -/
private instance finiteExistsDecision {n : Nat} (P : Fin n → Prop)
    [DecidablePred P] : Decidable (∃ i : Fin n, P i) :=
  decidable_of_iff (∃ i : Nat, ∃ hi : i<n, P ⟨i,hi⟩)
    ⟨fun ⟨i,hi,hp⟩ => ⟨⟨i,hi⟩,hp⟩,
     fun ⟨⟨i,hi⟩,hp⟩ => ⟨i,hi,hp⟩⟩

structure CaseRecord where
  inputs : Ports
  retained : Bool
deriving DecidableEq

structure SeedRecord where
  source : HistoryId
  target : HistoryId
  word : Five
deriving DecidableEq

/-- All fields must be transcribed from the immutable original arrays.
The constructor does not establish any completeness or acceptance. -/
structure Tables where
  four : HistoryId → Four
  fourOutgoing : HistoryId → List Nat
  cases : CaseId → CaseRecord
  seed : SeedId → SeedRecord

def CaseAvailable (D : Tables) (p : Ports) : Prop :=
  ∃ i : CaseId, (D.cases i).inputs=p ∧ (D.cases i).retained=true

instance (D : Tables) (p : Ports) : Decidable (CaseAvailable D p) := by
  unfold CaseAvailable
  infer_instance

def CachedFourSupport (D : Tables) (w : Four) : Prop :=
  (phase w.a).val%2=0 → ∀ k : Column, CaseAvailable D (ports w k)

instance (D : Tables) (w : Four) : Decidable (CachedFourSupport D w) := by
  unfold CachedFourSupport
  infer_instance

def CachedFilters (D : Tables) (w : Five) : Prop :=
  OriginalFive w ∧ OuterFive w ∧
  StrongFour w.prefix ∧ StrongFour w.suffix ∧
  CachedFourSupport D w.prefix ∧ CachedFourSupport D w.suffix

instance (D : Tables) (w : Five) : Decidable (CachedFilters D w) := by
  unfold CachedFilters
  infer_instance

/-- Only false flags require a support proof. Positive flags never
certify a physical hidden witness and are not searched again here. -/
def CatalogNegativeRow (D : Tables) (i : CaseId) : Prop :=
  (D.cases i).retained=false → ¬ SupportedPorts (D.cases i).inputs

instance (D : Tables) (i : CaseId) : Decidable (CatalogNegativeRow D i) := by
  unfold CatalogNegativeRow
  infer_instance

def CatalogCoverageRow (D : Tables) (i : HistoryId) : Prop :=
  (phase (D.four i).a).val%2=0 → ∀ k : Column,
    ∃ r : CaseId, (D.cases r).inputs=ports (D.four i) k

instance (D : Tables) (i : HistoryId) : Decidable (CatalogCoverageRow D i) := by
  unfold CatalogCoverageRow
  infer_instance

def BaseWalkFour (w : Four) : Prop :=
  SavedCore159Adjacency.Adjacent w.a w.b ∧ SavedCore159Adjacency.Adjacent w.b w.c ∧ SavedCore159Adjacency.Adjacent w.c w.d
def BaseWalkFive (w : Five) : Prop :=
  SavedCore159Adjacency.Adjacent w.a w.b ∧ SavedCore159Adjacency.Adjacent w.b w.c ∧
  SavedCore159Adjacency.Adjacent w.c w.d ∧ SavedCore159Adjacency.Adjacent w.d w.e

/-- Iterate the actual saved adjacency; never scan all159 target IDs. -/
def baseSuccessors (i : Base) : List Base :=
  (SavedCore159Adjacency.savedAdjacency.getD i.val []).attach.map fun j =>
    ⟨j.val,SavedCore159Adjacency.saved_index_bound i j.val j.property⟩

theorem mem_baseSuccessors (i j : Base) :
    j ∈ baseSuccessors i ↔ SavedCore159Adjacency.Adjacent i j := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨k,_hk,heq⟩
    have hv : k.val=j.val := congrArg Fin.val heq
    change j.val ∈ SavedCore159Adjacency.savedAdjacency.getD i.val []
    rw [← hv]
    exact k.property
  · intro h
    apply List.mem_map.mpr
    refine ⟨⟨j.val,h⟩,by simp,?_⟩
    apply Fin.ext
    rfl

def FourPresent (D : Tables) (w : Four) : Prop :=
  ∃ i : HistoryId, D.four i=w

instance (D : Tables) (w : Four) : Decidable (FourPresent D w) := by
  unfold FourPresent
  infer_instance

/-- Pure sparse-list completeness: only the original recorded159 rows
are traversed, with the original cheap four-row filters. -/
def FourCoverageRow (D : Tables) (a : Base) : Prop :=
  (baseSuccessors a).all (fun b =>
    (baseSuccessors b).all (fun c =>
      (baseSuccessors c).all (fun d =>
        if OriginalFour ⟨a,b,c,d⟩
        then decide (FourPresent D ⟨a,b,c,d⟩) else true)))=true

instance (D : Tables) (a : Base) : Decidable (FourCoverageRow D a) := by
  unfold FourCoverageRow
  infer_instance

def SeedPresent (D : Tables) (w : Five) : Prop :=
  ∃ q : SeedId, (D.seed q).word=w

instance (D : Tables) (w : Five) : Decidable (SeedPresent D w) := by
  unfold SeedPresent
  infer_instance

/-- Positive membership is decided FIRST. Rejected extensions use only
the cheap named masks and the proven catalog flags, not a repeated
existential support search for each edge. -/
def FiveAlternative (D : Tables) (w : Five) : Prop :=
  SeedPresent D w ∨ ¬ CachedFilters D w

instance (D : Tables) (w : Five) : Decidable (FiveAlternative D w) := by
  unfold FiveAlternative
  infer_instance

def FiveCoverageRow (D : Tables) (i : HistoryId) : Prop :=
  (baseSuccessors (D.four i).d).all
    (fun e => decide (FiveAlternative D (extend (D.four i) e)))=true

instance (D : Tables) (i : HistoryId) : Decidable (FiveCoverageRow D i) := by
  unfold FiveCoverageRow
  infer_instance

/-- The positive result preserves both original four-history IDs and
their exact saved arrow, not merely a five-value list. -/
def SeedShapeRow (D : Tables) (q : SeedId) : Prop :=
  D.four (D.seed q).source=(D.seed q).word.prefix ∧
  D.four (D.seed q).target=(D.seed q).word.suffix ∧
  (D.seed q).target.val ∈ D.fourOutgoing (D.seed q).source

instance (D : Tables) (q : SeedId) : Decidable (SeedShapeRow D q) := by
  unfold SeedShapeRow
  infer_instance

structure Certificate (D : Tables) : Prop where
  fourCoverage : ∀ a : Base, FourCoverageRow D a
  catalogNegative : ∀ i : CaseId, CatalogNegativeRow D i
  catalogCoverage : ∀ i : HistoryId, CatalogCoverageRow D i
  fiveCoverage : ∀ i : HistoryId, FiveCoverageRow D i
  seedShape : ∀ q : SeedId, SeedShapeRow D q

theorem four_present_of_walk (D : Tables)
    (covered : ∀ a : Base, FourCoverageRow D a)
    (w : Four) (walk : BaseWalkFour w) (filters : OriginalFour w) :
    FourPresent D w := by
  rcases walk with ⟨hab,hbc,hcd⟩
  have h0 := covered w.a
  have h1 := List.all_eq_true.mp h0 w.b ((mem_baseSuccessors w.a w.b).2 hab)
  have h2 := List.all_eq_true.mp h1 w.c ((mem_baseSuccessors w.b w.c).2 hbc)
  have h3 := List.all_eq_true.mp h2 w.d ((mem_baseSuccessors w.c w.d).2 hcd)
  change (if OriginalFour w then decide (FourPresent D w) else true)=true at h3
  rw [if_pos filters] at h3
  exact of_decide_eq_true h3

theorem support_implies_cached (D : Tables)
    (negative : ∀ i : CaseId, CatalogNegativeRow D i)
    (covered : ∀ i : HistoryId, CatalogCoverageRow D i)
    (i : HistoryId) (support : FourSupport (D.four i)) :
    CachedFourSupport D (D.four i) := by
  intro he k
  obtain ⟨r,hr⟩ := covered i he k
  have hs : SupportedPorts (D.cases r).inputs := by
    rw [hr]
    exact support he k
  cases hb : (D.cases r).retained with
  | false => exact False.elim (negative r hb hs)
  | true => exact ⟨r,hr,hb⟩

theorem cached_filters_of_necessary (D : Tables)
    (cert : Certificate D) (w : Five)
    (walk : BaseWalkFive w) (filters : NecessaryFilters w) :
    CachedFilters D w := by
  rcases walk with ⟨hab,hbc,hcd,hde⟩
  rcases filters with ⟨ho,houter,hs0,hs1,hp0,hp1⟩
  obtain ⟨u,hu⟩ := four_present_of_walk D cert.fourCoverage w.prefix
    ⟨hab,hbc,hcd⟩ ho.1
  obtain ⟨v,hv⟩ := four_present_of_walk D cert.fourCoverage w.suffix
    ⟨hbc,hcd,hde⟩ ho.2.1
  refine ⟨ho,houter,hs0,hs1,?_,?_⟩
  · rw [← hu]
    apply support_implies_cached D cert.catalogNegative cert.catalogCoverage u
    rw [hu]
    exact hp0
  · rw [← hv]
    apply support_implies_cached D cert.catalogNegative cert.catalogCoverage v
    rw [hv]
    exact hp1

/-- The exact missing finite implication. All physical necessity and
normalization premises are represented explicitly by NecessaryFilters;
none is inferred from core membership or from a periodic literal. -/
theorem saved_five_membership (D : Tables) (cert : Certificate D)
    (w : Five) (walk : BaseWalkFive w) (filters : NecessaryFilters w) :
    ∃ q : SeedId,
      (D.seed q).word=w ∧
      D.four (D.seed q).source=w.prefix ∧
      D.four (D.seed q).target=w.suffix ∧
      (D.seed q).target.val ∈ D.fourOutgoing (D.seed q).source := by
  have cached := cached_filters_of_necessary D cert w walk filters
  rcases walk with ⟨hab,hbc,hcd,hde⟩
  obtain ⟨u,hu⟩ := four_present_of_walk D cert.fourCoverage w.prefix
    ⟨hab,hbc,hcd⟩ filters.1.1
  have he : w.e ∈ baseSuccessors (D.four u).d := by
    rw [hu]
    exact (mem_baseSuccessors w.d w.e).2 hde
  have hrow := List.all_eq_true.mp (cert.fiveCoverage u) w.e he
  have halt : FiveAlternative D w := by
    have h := of_decide_eq_true hrow
    simpa only [hu,extend,Five.prefix] using h
  rcases halt with hp | hn
  · obtain ⟨q,hq⟩ := hp
    rcases cert.seedShape q with ⟨hs,ht,he⟩
    refine ⟨q,hq,?_,?_,he⟩
    · simpa only [hq] using hs
    · simpa only [hq] using ht
  · exact False.elim (hn cached)

/-- The imported saved159 theorem supplies the four base arrows.
Target codes remain exact bounded-core IDs; no unbounded encode
injectivity or global physical Entry is introduced. -/
theorem computed_five_membership (D : Tables) (cert : Certificate D)
    (w : Five)
    (hab : coreId w.b ∈ (computedRow (coreId w.a)).getD [])
    (hbc : coreId w.c ∈ (computedRow (coreId w.b)).getD [])
    (hcd : coreId w.d ∈ (computedRow (coreId w.c)).getD [])
    (hde : coreId w.e ∈ (computedRow (coreId w.d)).getD [])
    (filters : NecessaryFilters w) :
    ∃ q : SeedId,
      (D.seed q).word=w ∧
      D.four (D.seed q).source=w.prefix ∧
      D.four (D.seed q).target=w.suffix ∧
      (D.seed q).target.val ∈ D.fourOutgoing (D.seed q).source :=
  saved_five_membership D cert w
    ⟨(SavedCore159Adjacency.computed_edge_iff_saved w.a w.b).1 hab,
     (SavedCore159Adjacency.computed_edge_iff_saved w.b w.c).1 hbc,
     (SavedCore159Adjacency.computed_edge_iff_saved w.c w.d).1 hcd,
     (SavedCore159Adjacency.computed_edge_iff_saved w.d w.e).1 hde⟩ filters


/-- A closed row check outside its finite domain is True. This permits
a final partial block without evaluating an out-of-range table entry. -/
def BoundedAt {n : Nat} (P : Fin n → Prop) (k : Nat) : Prop :=
  if h : k<n then P ⟨k,h⟩ else True

instance {n : Nat} (P : Fin n → Prop) [DecidablePred P] (k : Nat) :
    Decidable (BoundedAt P k) := by
  unfold BoundedAt
  split <;> infer_instance

def Block16 {n : Nat} (P : Fin n → Prop) (b : Nat) : Prop :=
  ∀ j : Fin 16, BoundedAt P (16*b+j.val)

instance {n : Nat} (P : Fin n → Prop) [DecidablePred P] (b : Nat) :
    Decidable (Block16 P b) := by
  unfold Block16
  infer_instance

/-- Only bounded arithmetic assembles independent closed row proofs.
No graph search, physical induction, or new predicate evaluation is
performed by this implication. -/
theorem all_of_blocks {n blocks : Nat} (P : Fin n → Prop)
    (bound : n≤16*blocks)
    (checks : ∀ b : Fin blocks, Block16 P b.val) :
    ∀ i : Fin n, P i := by
  intro i
  have hi := i.isLt
  have hb : i.val/16<blocks := by omega
  have h := checks ⟨i.val/16,hb⟩ ⟨i.val%16,Nat.mod_lt _ (by decide)⟩
  change BoundedAt P (16*(i.val/16)+i.val%16) at h
  have he : 16*(i.val/16)+i.val%16=i.val := by omega
  rw [he] at h
  simpa only [BoundedAt,dif_pos i.isLt] using h

#print axioms all_of_blocks
#print axioms mem_baseSuccessors
#print axioms four_present_of_walk
#print axioms support_implies_cached
#print axioms cached_filters_of_necessary
#print axioms saved_five_membership
#print axioms computed_five_membership

end UniformSixRelaxationProbe.SavedFiveHistorySeedCoverage
