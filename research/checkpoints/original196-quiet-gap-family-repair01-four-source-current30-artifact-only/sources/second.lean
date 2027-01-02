import P196.OriginalCountObserver.StageThirtyThreeCompactMachine
import P196.OriginalCountObserver.FirstHit89QuietGapFamily

/-!
A concrete second predecessor condition for the entire quiet-gap family.
The selected even-width predecessor shares the original emitted successor
at every padding length. Its residue has exact period two.
Full raw depth-two equality therefore forces this SAME-successor witness.
This is a necessary condition; no joint-fibre uniqueness, H10 membership
of the selected predecessor, or literal196 membership is asserted.
-/
namespace P196.OriginalCountObserver.QuietGapResidueParentGuard

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoBase
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
  (residueObserver full_base_refines_residue)
open P196.OriginalCountObserver.FirstHit89QuietGapFamily (family)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def residueParent (k : Nat) : Word :=
  ⟨[17, 0, 10, 2, 0, 0, 0, 0, 11, 1, 0, 8, 0] ++
    List.replicate k 0, none⟩

def parentResidue (k : Nat) : Fin 11 :=
  residueObserver.run ⟨5, by decide⟩ (List.replicate k 0)

private def quiet : State := ⟨1, 0, 0, 0, true⟩

private theorem quiet_edge : Transition quiet 0 quiet := by decide
private theorem quiet_emit : emit quiet 0 0 = 0 := rfl

private theorem quiet_path (k : Nat) :
    PairPath quiet (List.replicate k 0) (List.replicate k 0) quiet := by
  induction k with
  | zero => exact PairPath.nil _
  | succ k ih =>
    have hstep := PairPath.cons quiet_edge ih
    change PairPath quiet (0 :: List.replicate k 0)
      (emit quiet 0 0 :: List.replicate k 0) quiet at hstep
    simpa only [List.replicate_succ, quiet_emit] using hstep

private theorem path_append {s t u : State} {xs ys zs ws : List Nat}
    (h : PairPath s xs ys t) (h' : PairPath t zs ws u) :
    PairPath s (xs ++ zs) (ys ++ ws) u := by
  induction h with
  | nil _ => exact h'
  | cons he ht ih => exact PairPath.cons he (ih h')

private theorem prefix_path :
    PairPath (initial 1)
      [17, 0, 10, 2, 0, 0, 0, 0, 11, 1, 0, 8, 0]
      [8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] quiet := by
  apply PairPath.cons (t := ⟨1, 1, 0, 7, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 1, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 2, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 1, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 8, true⟩) (by decide)
  apply PairPath.cons (t := quiet) (by decide)
  exact PairPath.nil _

/-- One exact original edge for every padding length, with a true even center. -/
theorem residue_parent_edge (k : Nat) :
    Ready (residueParent k) ∧ stepWord (residueParent k) = family k := by
  change Ready
      (⟨[17, 0, 10, 2, 0, 0, 0, 0, 11, 1, 0, 8, 0] ++
        List.replicate k 0, none⟩ : Word) ∧
    stepWord
      (⟨[17, 0, 10, 2, 0, 0, 0, 0, 11, 1, 0, 8, 0] ++
        List.replicate k 0, none⟩ : Word) =
      ⟨[8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] ++
        List.replicate k 0, some 0⟩
  have h := pairPath_semantics 1 (by decide)
    ([17, 0, 10, 2, 0, 0, 0, 0, 11, 1, 0, 8, 0] ++ List.replicate k 0)
    ([8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] ++ List.replicate k 0)
    quiet none (path_append prefix_path (quiet_path k)) (by decide)
  refine ⟨h.1, ?_⟩
  simpa [terminalExtra, terminalCenter, quiet] using h.2

theorem residue_parent_count (k : Nat) :
    (residueParent k).pairs.length = 13 + k := by
  simp [residueParent]
  omega

private theorem prefix_residue :
    residueObserver.run residueObserver.start
      [17, 0, 10, 2, 0, 0, 0, 0, 11, 1, 0, 8, 0] =
      (⟨5, by decide⟩ : Fin 11) := by decide

theorem residue_parent_observation (k : Nat) :
    observation residueObserver (residueParent k) =
      (parentResidue k, none) := by
  apply Prod.ext
  · change residueObserver.run residueObserver.start
        ([17, 0, 10, 2, 0, 0, 0, 0, 11, 1, 0, 8, 0] ++ List.replicate k 0) =
        parentResidue k
    rw [DFA.run_append, prefix_residue]
    rfl
  · rfl

theorem parent_residue_zero :
    parentResidue 0 = (⟨5, by decide⟩ : Fin 11) := rfl

theorem parent_residue_one :
    parentResidue 1 = (⟨6, by decide⟩ : Fin 11) := rfl

theorem parent_residue_period_two (k : Nat) :
    parentResidue (k + 2) = parentResidue k := by
  simp only [parentResidue, List.replicate_succ, DFA.run_cons]
  rfl

/-- The residue witness belongs to the SAME original successor v.
No separately existential history is combined with this witness. -/
theorem full_raw_residue_parent (k : Nat) (v : Word)
    (he : fullRawSignature v = fullRawSignature (family k)) :
    ∃ r : Word, Ready r ∧ v = stepWord r ∧
      r.pairs.length = 13 + k ∧
      observation residueObserver r = (parentResidue k, none) := by
  have hp := counted_carry_depth_one_projection (family k) v he.symm
  have hc : (family k).pairs.length = v.pairs.length :=
    congrArg Prod.fst hp
  have hpre : prefixObservation fullBase fullBase (family k) =
      prefixObservation fullBase fullBase v :=
    congrArg (fun z => z.2.2) hp
  have ho : observation (observer fullBase fullBase) (family k) =
      observation (observer fullBase fullBase) v :=
    counted_prefix_observation_eq fullBase fullBase (family k) v hc hpre
  obtain ⟨r, hr, hv, hn, hobs⟩ :=
    observer_matches_same_count_predecessor fullBase fullBase
      (family k) v (residueParent k) ho hc
      (residue_parent_edge k).1 (residue_parent_edge k).2.symm
  have hrun : residueObserver.run residueObserver.start r.pairs =
      residueObserver.run residueObserver.start (residueParent k).pairs :=
    full_base_refines_residue r.pairs (residueParent k).pairs
      (congrArg Prod.fst hobs)
  have hcenter : r.center = (residueParent k).center :=
    congrArg Prod.snd hobs
  have hres : observation residueObserver r =
      observation residueObserver (residueParent k) :=
    Prod.ext hrun hcenter
  refine ⟨r, hr, hv, hn.trans (residue_parent_count k), ?_⟩
  exact hres.trans (residue_parent_observation k)

#print axioms residue_parent_edge
#print axioms residue_parent_observation
#print axioms parent_residue_period_two
#print axioms full_raw_residue_parent

end P196.OriginalCountObserver.QuietGapResidueParentGuard
