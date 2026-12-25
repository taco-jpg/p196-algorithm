import P196.UniformSixRelaxationProbe.FiniteRetainedHistoryFold
import P196.UniformSixRelaxationProbe.FiniteTenRowGapMonitor

/-!
Local successor completeness for the Query13 retained product.

A product node records an inherited parent ID and the new monitor state
AFTER its five-row history. Its outgoing row must equal the inherited
parent outgoing row after the incoming-token rejection test, with each
retained parent target paired with the exact new after-state.

The finite row check uses only the supplied outgoing lists. It does not
enumerate all possible parent targets or search for hidden witnesses.
Parent table completeness and one represented Entry remain explicit.
The existing finite_history_fold performs the only path induction.
No concrete Query13 output, graph count, Entry, old completeness,
physical coverage, normalization transport, or hidden period is asserted.
-/
namespace UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The exact two coordinates of each saved product-node payload. -/
structure Product {bCount qCount : Nat} (P : FiniteRetainedHistoryFold.Table bCount qCount) where
  count : Nat
  parent : Fin count → Fin P.count
  after : Fin count → FiniteFourteenStateEightWordMonitor.PackedState
  outgoing : Fin count → List (Fin count)

/-- This premise binds the inherited table's Bool relation to its saved
outgoing lists. It does not certify inherited table completeness. -/
def ParentEdgesAgree {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count)) : Prop :=
  ∀ p r, P.edge p r=true ↔ r∈parentOutgoing p

private instance packedMonitorDecidable (q : FiniteFourteenStateEightWordMonitor.PackedState)
    (x : FiniteFourteenStateEightWordMonitor.Observation) : Decidable (FiniteTenRowGapMonitor.packedMonitorOK q x) := by
  unfold FiniteTenRowGapMonitor.packedMonitorOK FiniteTenRowGapMonitor.monitorOK
  infer_instance

/-- Incoming observation: the last saved core ID of the parent TARGET. -/
def incoming {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount) (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (r : Fin P.count) : FiniteFourteenStateEightWordMonitor.Observation :=
  observe (P.history r FiniteRetainedHistoryFold.lastIndex)

/-- The required row is obtained by filtering only the supplied parent
outgoing list, preserving its order and every retained entry. -/
def expectedRow {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P)
    (u : Fin D.count) : List (Fin P.count × FiniteFourteenStateEightWordMonitor.PackedState) :=
  ((parentOutgoing (D.parent u)).filter
    (fun r => decide (FiniteTenRowGapMonitor.packedMonitorOK (D.after u) (incoming P observe r)))).map
      (fun r => (r,FiniteTenRowGapMonitor.packedDelta (D.after u) (incoming P observe r)))

/-- Each entry comes from an actual recorded product arrow. -/
def recordedRow {bCount qCount : Nat}
    {P : FiniteRetainedHistoryFold.Table bCount qCount} (D : Product P)
    (u : Fin D.count) : List (Fin P.count × FiniteFourteenStateEightWordMonitor.PackedState) :=
  (D.outgoing u).map (fun v => (D.parent v,D.after v))

def RowCertificate {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P)
    (u : Fin D.count) : Prop :=
  recordedRow D u=expectedRow P parentOutgoing observe D u

instance rowCertificateDecidable {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P)
    (u : Fin D.count) :
    Decidable (RowCertificate P parentOutgoing observe D u) := by
  unfold RowCertificate
  infer_instance

/-- A finite certificate is supplied for EVERY retained product node,
including nodes first discovered after the canonical seeds. -/
def RowsCertified {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P) : Prop :=
  ∀ u : Fin D.count, RowCertificate P parentOutgoing observe D u

instance rowsCertifiedDecidable {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (D : Product P) :
    Decidable (RowsCertified P parentOutgoing observe D) := by
  unfold RowsCertified
  infer_instance

/-- The exact permitted parent target has a recorded product successor;
no existential scan over all product IDs is used by the row certificate. -/
theorem row_certificate_successor {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P)
    (u : Fin D.count)
    (cert : RowCertificate P parentOutgoing observe D u)
    (r : Fin P.count) (hr : r∈parentOutgoing (D.parent u))
    (ha : FiniteTenRowGapMonitor.packedMonitorOK (D.after u) (incoming P observe r)) :
    ∃ v : Fin D.count, v∈D.outgoing u ∧ D.parent v=r ∧
      D.after v=FiniteTenRowGapMonitor.packedDelta (D.after u) (incoming P observe r) := by
  have hf : r∈(parentOutgoing (D.parent u)).filter
      (fun r' => decide
        (FiniteTenRowGapMonitor.packedMonitorOK (D.after u) (incoming P observe r'))) := by
    exact List.mem_filter.mpr ⟨hr,by simpa using ha⟩
  have he : (r,FiniteTenRowGapMonitor.packedDelta (D.after u) (incoming P observe r))∈
      expectedRow P parentOutgoing observe D u :=
    List.mem_map.mpr ⟨r,hf,rfl⟩
  change recordedRow D u=expectedRow P parentOutgoing observe D u at cert
  have hs : (r,FiniteTenRowGapMonitor.packedDelta (D.after u) (incoming P observe r))∈
      recordedRow D u := by
    rw [cert]
    exact he
  obtain ⟨v,hv,hpair⟩ := List.mem_map.mp hs
  exact ⟨v,hv,congrArg Prod.fst hpair,congrArg Prod.snd hpair⟩

/-- Exact row equality also excludes an extra recorded arrow with an
incorrect parent, rejection outcome, or new after-state. -/
theorem row_certificate_arrow {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P)
    (u : Fin D.count)
    (cert : RowCertificate P parentOutgoing observe D u)
    (v : Fin D.count) (hv : v∈D.outgoing u) :
    D.parent v∈parentOutgoing (D.parent u) ∧
      FiniteTenRowGapMonitor.packedMonitorOK (D.after u) (incoming P observe (D.parent v)) ∧
      D.after v=FiniteTenRowGapMonitor.packedDelta (D.after u) (incoming P observe (D.parent v)) := by
  have hs : (D.parent v,D.after v)∈recordedRow D u :=
    List.mem_map.mpr ⟨v,hv,rfl⟩
  change recordedRow D u=expectedRow P parentOutgoing observe D u at cert
  rw [cert] at hs
  obtain ⟨r,hr,hpair⟩ := List.mem_map.mp hs
  obtain ⟨hedge,hallow⟩ := List.mem_filter.mp hr
  have hp : r=D.parent v := congrArg Prod.fst hpair
  have hq : FiniteTenRowGapMonitor.packedDelta (D.after u) (incoming P observe r)=D.after v :=
    congrArg Prod.snd hpair
  refine ⟨?_,?_,?_⟩
  · simpa only [hp] using hedge
  · simpa only [hp,decide_eq_true_eq] using hallow
  · simpa only [hp] using hq.symm

/-- A canonical seed scans the parent's five saved observations once.
The periodic extension below is used only at indices 0..4 of that scan. -/
def seedStream {bCount qCount : Nat} (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (p : Fin P.count) (j : Nat) : Fin bCount :=
  P.history p ⟨j%5,Nat.mod_lt _ (by decide)⟩

def seedAfter {bCount qCount : Nat} (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (p : Fin P.count) :
    FiniteFourteenStateEightWordMonitor.PackedState :=
  FiniteRetainedHistoryFold.scan (fun q a => FiniteTenRowGapMonitor.packedDelta q (observe a))
    FiniteTenRowGapMonitor.packedReset (seedStream P p) 5

/-- This optional finite data certificate matches the program's canonical
numeric seed IDs. It alone is NOT a physical Entry theorem. -/
def CanonicalSeeds {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount) (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (D : Product P) (seed : Fin P.count → Fin D.count) : Prop :=
  ∀ p, (seed p).val=p.val ∧ D.parent (seed p)=p ∧
    D.after (seed p)=seedAfter P observe p

instance canonicalSeedsDecidable {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (D : Product P) (seed : Fin P.count → Fin D.count) :
    Decidable (CanonicalSeeds P observe D seed) := by
  unfold CanonicalSeeds
  infer_instance

/-- The inherited monitor is kept as a separate exact component. -/
abbrev JointState (qCount : Nat) := Fin (2744*qCount)

def join {qCount : Nat} (old : Fin qCount) (fresh : FiniteFourteenStateEightWordMonitor.PackedState) :
    JointState qCount :=
  ⟨2744*old.val+fresh.val,by
    have ho := old.isLt
    have hf := fresh.isLt
    omega⟩

def oldPart {qCount : Nat} (q : JointState qCount) : Fin qCount :=
  ⟨q.val/2744,by
    have hq := q.isLt
    omega⟩

def freshPart {qCount : Nat} (q : JointState qCount) : FiniteFourteenStateEightWordMonitor.PackedState :=
  ⟨q.val%2744,Nat.mod_lt _ (by decide)⟩

private theorem oldPart_join {qCount : Nat}
    (old : Fin qCount) (fresh : FiniteFourteenStateEightWordMonitor.PackedState) :
    oldPart (join old fresh)=old := by
  apply Fin.ext
  change (2744*old.val+fresh.val)/2744=old.val
  have hf := fresh.isLt
  omega

private theorem freshPart_join {qCount : Nat}
    (old : Fin qCount) (fresh : FiniteFourteenStateEightWordMonitor.PackedState) :
    freshPart (join old fresh)=fresh := by
  apply Fin.ext
  change (2744*old.val+fresh.val)%2744=fresh.val
  have hf := fresh.isLt
  omega

def jointDelta {bCount qCount : Nat}
    (oldDelta : Fin qCount → Fin bCount → Fin qCount)
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (q : JointState qCount) (a : Fin bCount) : JointState qCount :=
  join (oldDelta (oldPart q) a) (FiniteTenRowGapMonitor.packedDelta (freshPart q) (observe a))

def jointMonitorOK {bCount qCount : Nat}
    (oldMonitorOK : Fin qCount → Fin bCount → Prop)
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (q : JointState qCount) (a : Fin bCount) : Prop :=
  oldMonitorOK (oldPart q) a ∧ FiniteTenRowGapMonitor.packedMonitorOK (freshPart q) (observe a)

/-- History and inherited monitor are pulled back through the exact
saved parent ID. The new state is an AFTER-state, not a fresh reset. -/
def productTable {bCount qCount : Nat}
    {P : FiniteRetainedHistoryFold.Table bCount qCount} (D : Product P) :
    FiniteRetainedHistoryFold.Table bCount (2744*qCount) where
  count := D.count
  history := fun u => P.history (D.parent u)
  monitor := fun u => join (P.monitor (D.parent u)) (D.after u)
  edge := fun u v => decide (v∈D.outgoing u)

/-- The only new completeness step. The parent supplies a successor for
the SAME next core ID; the certified list row supplies its exact product
copy. Every inherited condition stays in the parent premise. -/
theorem product_successor_complete {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P)
    (baseEdge : Fin bCount → Fin bCount → Prop)
    (windowOK : FiniteRetainedHistoryFold.Word bCount → Fin bCount → Prop)
    (oldMonitorOK : Fin qCount → Fin bCount → Prop)
    (oldDelta : Fin qCount → Fin bCount → Fin qCount)
    (edges : ParentEdgesAgree P parentOutgoing)
    (rows : RowsCertified P parentOutgoing observe D)
    (parentComplete :
      FiniteRetainedHistoryFold.SuccessorComplete P baseEdge windowOK oldMonitorOK oldDelta) :
    FiniteRetainedHistoryFold.SuccessorComplete (productTable D) baseEdge windowOK
      (jointMonitorOK oldMonitorOK observe) (jointDelta oldDelta observe) := by
  intro u a hready
  change baseEdge (P.history (D.parent u) FiniteRetainedHistoryFold.lastIndex) a ∧
    windowOK (P.history (D.parent u)) a ∧
    jointMonitorOK oldMonitorOK observe
      (join (P.monitor (D.parent u)) (D.after u)) a at hready
  obtain ⟨hb,hw,hm⟩ := hready
  have hmon : oldMonitorOK (P.monitor (D.parent u)) a ∧
      FiniteTenRowGapMonitor.packedMonitorOK (D.after u) (observe a) := by
    simpa only [jointMonitorOK,oldPart_join,freshPart_join] using hm
  obtain ⟨r,he,hh,hq⟩ :=
    parentComplete (D.parent u) a ⟨hb,hw,hmon.1⟩
  have hr : r∈parentOutgoing (D.parent u) :=
    (edges (D.parent u) r).1 he
  have hlast : P.history r FiniteRetainedHistoryFold.lastIndex=a := by
    have ht := congrArg (fun w : FiniteRetainedHistoryFold.Word bCount => w FiniteRetainedHistoryFold.lastIndex) hh
    simpa [FiniteRetainedHistoryFold.shift,FiniteRetainedHistoryFold.lastIndex] using ht
  have hi : incoming P observe r=observe a :=
    congrArg observe hlast
  have ha : FiniteTenRowGapMonitor.packedMonitorOK (D.after u) (incoming P observe r) := by
    rw [hi]
    exact hmon.2
  obtain ⟨v,hv,hparent,hafter⟩ :=
    row_certificate_successor P parentOutgoing observe D u (rows u) r hr ha
  refine ⟨v,?_,?_,?_⟩
  · change decide (v∈D.outgoing u)=true
    simpa using hv
  · change P.history (D.parent v)=FiniteRetainedHistoryFold.shift (P.history (D.parent u)) a
    rw [hparent]
    exact hh
  · change join (P.monitor (D.parent v)) (D.after v)=
      jointDelta oldDelta observe
        (join (P.monitor (D.parent u)) (D.after u)) a
    simp only [jointDelta,oldPart_join,freshPart_join]
    rw [hparent,hafter,hi,hq]

/-- Reuse the accepted finite fold. The represented Entry and finite
admissibility of BOTH the inherited and new monitors remain explicit.
This proof contains no new recursion or path induction. -/
theorem finite_product_fold {bCount qCount : Nat}
    (P : FiniteRetainedHistoryFold.Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation) (D : Product P)
    (baseEdge : Fin bCount → Fin bCount → Prop)
    (windowOK : FiniteRetainedHistoryFold.Word bCount → Fin bCount → Prop)
    (oldMonitorOK : Fin qCount → Fin bCount → Prop)
    (oldDelta : Fin qCount → Fin bCount → Fin qCount)
    (allowedReset : JointState qCount → Prop)
    (seed : JointState qCount) (a : Nat → Fin bCount) (n : Nat)
    (edges : ParentEdgesAgree P parentOutgoing)
    (rows : RowsCertified P parentOutgoing observe D)
    (parentComplete :
      FiniteRetainedHistoryFold.SuccessorComplete P baseEdge windowOK oldMonitorOK oldDelta)
    (entry : FiniteRetainedHistoryFold.Entry (productTable D) (jointDelta oldDelta observe)
      allowedReset seed a)
    (base : ∀ j, j<n → baseEdge (a (j+4)) (a (j+5)))
    (windows : ∀ j, j<n → windowOK (FiniteRetainedHistoryFold.window a j) (a (j+5)))
    (monitors : ∀ j, j<n →
      jointMonitorOK oldMonitorOK observe
        (FiniteRetainedHistoryFold.scan (jointDelta oldDelta observe) seed a (j+5)) (a (j+5))) :
    ∃ f : Nat → Fin D.count,
      FiniteRetainedHistoryFold.Lifted (productTable D) (jointDelta oldDelta observe) seed a n f := by
  exact FiniteRetainedHistoryFold.finite_history_fold (productTable D) baseEdge windowOK
    (jointMonitorOK oldMonitorOK observe) (jointDelta oldDelta observe)
    allowedReset seed a n
    (product_successor_complete P parentOutgoing observe D
      baseEdge windowOK oldMonitorOK oldDelta edges rows parentComplete)
    entry base windows monitors

/-! The exact Query13 instantiation interface. These are data parameters,
not a claimed returned graph or a generated concrete certificate. -/
namespace Query13

/-- Parent cardinality and core-ID alphabet are fixed by the immutable
Query12 input. The inherited monitor carrier/encoding is supplied, not
inferred from the raw JSON or replaced by the new monitor. -/
structure ParentData (qCount : Nat) where
  history : Fin 2957 → FiniteRetainedHistoryFold.Word 159
  monitor : Fin 2957 → Fin qCount
  outgoing : Fin 2957 → List (Fin 2957)
  observe : Fin 159 → FiniteFourteenStateEightWordMonitor.Observation

def parentTable {qCount : Nat} (B : ParentData qCount) :
    FiniteRetainedHistoryFold.Table 159 qCount where
  count := 2957
  history := B.history
  monitor := B.monitor
  edge := fun p r => decide (r∈B.outgoing p)

/-- The future literal payload binds all retained product IDs and all
recorded outgoing rows. Product count is supplied by the one actual result. -/
structure Data (qCount : Nat) where
  parentData : ParentData qCount
  product : Product (parentTable parentData)
  seed : Fin 2957 → Fin product.count

def Certificate {qCount : Nat} (D : Data qCount) : Prop :=
  RowsCertified (parentTable D.parentData) D.parentData.outgoing
    D.parentData.observe D.product ∧
  CanonicalSeeds (parentTable D.parentData) D.parentData.observe D.product D.seed

instance certificateDecidable {qCount : Nat} (D : Data qCount) :
    Decidable (Certificate D) := by
  unfold Certificate
  infer_instance

/-- Conditional local completeness for the exact 2957-ID parent shape.
The inherited parent certificate is still an explicit argument. -/
theorem certificate_successor_complete {qCount : Nat}
    (D : Data qCount)
    (baseEdge : Fin 159 → Fin 159 → Prop)
    (windowOK : FiniteRetainedHistoryFold.Word 159 → Fin 159 → Prop)
    (oldMonitorOK : Fin qCount → Fin 159 → Prop)
    (oldDelta : Fin qCount → Fin 159 → Fin qCount)
    (cert : Certificate D)
    (parentComplete : FiniteRetainedHistoryFold.SuccessorComplete (parentTable D.parentData)
      baseEdge windowOK oldMonitorOK oldDelta) :
    FiniteRetainedHistoryFold.SuccessorComplete (productTable D.product) baseEdge windowOK
      (jointMonitorOK oldMonitorOK D.parentData.observe)
      (jointDelta oldDelta D.parentData.observe) := by
  have edges : ParentEdgesAgree (parentTable D.parentData)
      D.parentData.outgoing := by
    intro p r
    change decide (r∈D.parentData.outgoing p)=true ↔ r∈D.parentData.outgoing p
    simp only [decide_eq_true_eq]
  exact product_successor_complete (parentTable D.parentData)
    D.parentData.outgoing D.parentData.observe D.product
    baseEdge windowOK oldMonitorOK oldDelta edges cert.1 parentComplete

end Query13

#print axioms row_certificate_successor
#print axioms row_certificate_arrow
#print axioms product_successor_complete
#print axioms finite_product_fold
#print axioms Query13.certificate_successor_complete

end UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage
