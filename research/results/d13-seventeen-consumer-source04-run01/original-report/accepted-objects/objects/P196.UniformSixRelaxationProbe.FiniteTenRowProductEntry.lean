import P196.UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage

/-! Hereditary Entry for the retained ten-row monitor product.

The inherited parent Entry supplies ONE saved parent ID for the same first
five observations and its exact old monitor scan. CanonicalSeeds supplies
the product copy of that ID after scanning those same five observations
from the new packed reset. No new physical Entry premise is introduced.

The new reset predicate retains the old allowed reset and fixes only the
new component to packedReset. Joint scans remain persistent afterwards.
Any later finite path is obtained from the existing finite_product_fold;
this module contains no new path induction or concrete table certificate. -/
namespace UniformSixRelaxationProbe.FiniteTenRowProductEntry

open FiniteRetainedHistoryFold
open FiniteTenRowProductSuccessorCoverage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- Only the consumed prefix affects a scan. -/
theorem scan_prefix_congr {bCount qCount : Nat}
    (delta : Fin qCount → Fin bCount → Fin qCount)
    (seed : Fin qCount) (a b : Nat → Fin bCount) (n : Nat) :
    (∀ j, j<n → a j=b j) →
      scan delta seed a n=scan delta seed b n := by
  induction n with
  | zero =>
    intro _h
    rfl
  | succ n ih =>
    intro h
    change delta (scan delta seed a n) (a n)=
      delta (scan delta seed b n) (b n)
    rw [ih (fun j hj => h j (by omega)),h n (Nat.lt_succ_self n)]

/-- The modulo-five implementation is used only at indices below five.
No periodic extension of the actual stream is asserted. -/
theorem seed_after_five {bCount qCount : Nat}
    (P : Table bCount qCount)
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (p : Fin P.count) (a : Nat → Fin bCount)
    (history : P.history p=window a 0) :
    seedAfter P observe p=
      scan (fun q v => FiniteTenRowGapMonitor.packedDelta q (observe v))
        FiniteTenRowGapMonitor.packedReset a 5 := by
  unfold seedAfter
  apply scan_prefix_congr
  intro j hj
  change P.history p ⟨j%5,Nat.mod_lt _ (by decide)⟩=a j
  rw [history]
  change a (0+j%5)=a j
  rw [Nat.zero_add,Nat.mod_eq_of_lt hj]

private theorem old_part_join {qCount : Nat}
    (old : Fin qCount) (fresh : FiniteFourteenStateEightWordMonitor.PackedState) :
    oldPart (join old fresh)=old := by
  apply Fin.ext
  change (2744*old.val+fresh.val)/2744=old.val
  have hf := fresh.isLt
  omega

private theorem fresh_part_join {qCount : Nat}
    (old : Fin qCount) (fresh : FiniteFourteenStateEightWordMonitor.PackedState) :
    freshPart (join old fresh)=fresh := by
  apply Fin.ext
  change (2744*old.val+fresh.val)%2744=fresh.val
  have hf := fresh.isLt
  omega

private theorem joint_delta_join {bCount qCount : Nat}
    (oldDelta : Fin qCount → Fin bCount → Fin qCount)
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (old : Fin qCount) (fresh : FiniteFourteenStateEightWordMonitor.PackedState)
    (v : Fin bCount) :
    jointDelta oldDelta observe (join old fresh) v=
      join (oldDelta old v) (FiniteTenRowGapMonitor.packedDelta fresh (observe v)) := by
  simp only [jointDelta,old_part_join,fresh_part_join]

/-- One joint scan keeps both component scans on the same consumed stream. -/
theorem joint_scan {bCount qCount : Nat}
    (oldDelta : Fin qCount → Fin bCount → Fin qCount)
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (oldSeed : Fin qCount) (freshSeed : FiniteFourteenStateEightWordMonitor.PackedState)
    (a : Nat → Fin bCount) (n : Nat) :
    scan (jointDelta oldDelta observe) (join oldSeed freshSeed) a n=
      join (scan oldDelta oldSeed a n)
        (scan (fun q v => FiniteTenRowGapMonitor.packedDelta q (observe v)) freshSeed a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change jointDelta oldDelta observe
      (scan (jointDelta oldDelta observe) (join oldSeed freshSeed) a n) (a n)=
      join (oldDelta (scan oldDelta oldSeed a n) (a n))
        (FiniteTenRowGapMonitor.packedDelta
          (scan (fun q v => FiniteTenRowGapMonitor.packedDelta q (observe v)) freshSeed a n)
          (observe (a n)))
    rw [ih,joint_delta_join]

/-- Both transition tests use the actual component scans and one next ID. -/
theorem joint_scan_monitor_iff {bCount qCount : Nat}
    (oldDelta : Fin qCount → Fin bCount → Fin qCount)
    (oldMonitorOK : Fin qCount → Fin bCount → Prop)
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (oldSeed : Fin qCount) (freshSeed : FiniteFourteenStateEightWordMonitor.PackedState)
    (a : Nat → Fin bCount) (n : Nat) (v : Fin bCount) :
    jointMonitorOK oldMonitorOK observe
        (scan (jointDelta oldDelta observe) (join oldSeed freshSeed) a n) v ↔
      oldMonitorOK (scan oldDelta oldSeed a n) v ∧
      FiniteTenRowGapMonitor.packedMonitorOK
        (scan (fun q x => FiniteTenRowGapMonitor.packedDelta q (observe x)) freshSeed a n)
        (observe v) := by
  rw [joint_scan]
  simp only [jointMonitorOK,old_part_join,fresh_part_join]

/-- Exactly an allowed inherited reset paired with the new packed reset. -/
def canonicalAllowedReset {qCount : Nat}
    (oldAllowed : Fin qCount → Prop) (q : JointState qCount) : Prop :=
  ∃ oldSeed, oldAllowed oldSeed ∧
    q=join oldSeed FiniteTenRowGapMonitor.packedReset

/-- Parent Entry and canonical saved seeds produce product Entry for the
same five observations and the joint old/new reset. -/
theorem canonical_seeds_entry {bCount qCount : Nat}
    (P : Table bCount qCount)
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (D : Product P) (seedMap : Fin P.count → Fin D.count)
    (oldDelta : Fin qCount → Fin bCount → Fin qCount)
    (oldAllowed : Fin qCount → Prop) (oldSeed : Fin qCount)
    (a : Nat → Fin bCount)
    (canonical : CanonicalSeeds P observe D seedMap)
    (entry : Entry P oldDelta oldAllowed oldSeed a) :
    Entry (productTable D) (jointDelta oldDelta observe)
      (canonicalAllowedReset oldAllowed)
      (join oldSeed FiniteTenRowGapMonitor.packedReset) a := by
  rcases entry with ⟨hreset,p,hhistory,hmonitor⟩
  rcases canonical p with ⟨_hid,hparent,hafter⟩
  refine ⟨⟨oldSeed,hreset,rfl⟩,seedMap p,?_,?_⟩
  · change P.history (D.parent (seedMap p))=window a 0
    rw [hparent]
    exact hhistory
  · change join (P.monitor (D.parent (seedMap p))) (D.after (seedMap p))=
      scan (jointDelta oldDelta observe)
        (join oldSeed FiniteTenRowGapMonitor.packedReset) a 5
    rw [hparent,hafter,hmonitor,seed_after_five P observe p a hhistory]
    exact (joint_scan oldDelta observe oldSeed
      FiniteTenRowGapMonitor.packedReset a 5).symm

/-- Existing parent completeness and two actual scan admissibility facts
now suffice with parent Entry. The accepted fold supplies every later ID. -/
theorem finite_product_fold_from_parent_entry {bCount qCount : Nat}
    (P : Table bCount qCount)
    (parentOutgoing : Fin P.count → List (Fin P.count))
    (observe : Fin bCount → FiniteFourteenStateEightWordMonitor.Observation)
    (D : Product P) (seedMap : Fin P.count → Fin D.count)
    (baseEdge : Fin bCount → Fin bCount → Prop)
    (windowOK : Word bCount → Fin bCount → Prop)
    (oldMonitorOK : Fin qCount → Fin bCount → Prop)
    (oldDelta : Fin qCount → Fin bCount → Fin qCount)
    (oldAllowed : Fin qCount → Prop) (oldSeed : Fin qCount)
    (a : Nat → Fin bCount) (n : Nat)
    (edges : ParentEdgesAgree P parentOutgoing)
    (rows : RowsCertified P parentOutgoing observe D)
    (canonical : CanonicalSeeds P observe D seedMap)
    (parentComplete : SuccessorComplete P baseEdge windowOK oldMonitorOK oldDelta)
    (entry : Entry P oldDelta oldAllowed oldSeed a)
    (base : ∀ j, j<n → baseEdge (a (j+4)) (a (j+5)))
    (windows : ∀ j, j<n → windowOK (window a j) (a (j+5)))
    (oldMonitors : ∀ j, j<n →
      oldMonitorOK (scan oldDelta oldSeed a (j+5)) (a (j+5)))
    (freshMonitors : ∀ j, j<n →
      FiniteTenRowGapMonitor.packedMonitorOK
        (scan (fun q v => FiniteTenRowGapMonitor.packedDelta q (observe v))
          FiniteTenRowGapMonitor.packedReset a (j+5))
        (observe (a (j+5)))) :
    ∃ f : Nat → Fin D.count,
      Lifted (productTable D) (jointDelta oldDelta observe)
        (join oldSeed FiniteTenRowGapMonitor.packedReset) a n f := by
  apply finite_product_fold P parentOutgoing observe D baseEdge windowOK
    oldMonitorOK oldDelta (canonicalAllowedReset oldAllowed)
    (join oldSeed FiniteTenRowGapMonitor.packedReset) a n
    edges rows parentComplete
    (canonical_seeds_entry P observe D seedMap oldDelta oldAllowed oldSeed a canonical entry)
    base windows
  intro j hj
  exact (joint_scan_monitor_iff oldDelta oldMonitorOK observe oldSeed
    FiniteTenRowGapMonitor.packedReset a (j+5) (a (j+5))).2
    ⟨oldMonitors j hj,freshMonitors j hj⟩

namespace Query13

/-- The existing Query13 data certificate already contains exactly the
canonical-seed premise needed for hereditary Entry. Its concrete proof
and the inherited parent Entry remain separate supplied certificates. -/
theorem certificate_entry {qCount : Nat}
    (D : FiniteTenRowProductSuccessorCoverage.Query13.Data qCount)
    (oldDelta : Fin qCount → Fin 159 → Fin qCount)
    (oldAllowed : Fin qCount → Prop) (oldSeed : Fin qCount)
    (a : Nat → Fin 159)
    (cert : FiniteTenRowProductSuccessorCoverage.Query13.Certificate D)
    (entry : Entry
      (FiniteTenRowProductSuccessorCoverage.Query13.parentTable D.parentData)
      oldDelta oldAllowed oldSeed a) :
    Entry (productTable D.product)
      (jointDelta oldDelta D.parentData.observe)
      (canonicalAllowedReset oldAllowed)
      (join oldSeed FiniteTenRowGapMonitor.packedReset) a := by
  exact canonical_seeds_entry
    (FiniteTenRowProductSuccessorCoverage.Query13.parentTable D.parentData)
    D.parentData.observe D.product D.seed oldDelta oldAllowed oldSeed a cert.2 entry

end Query13

#print axioms scan_prefix_congr
#print axioms seed_after_five
#print axioms joint_scan
#print axioms joint_scan_monitor_iff
#print axioms canonical_seeds_entry
#print axioms finite_product_fold_from_parent_entry
#print axioms Query13.certificate_entry
end UniformSixRelaxationProbe.FiniteTenRowProductEntry
