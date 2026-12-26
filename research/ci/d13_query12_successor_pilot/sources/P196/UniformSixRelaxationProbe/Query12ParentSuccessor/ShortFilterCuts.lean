import P196.UniformSixRelaxationProbe.OriginalSeedQuery12Successor
import P196.UniformSixRelaxationProbe.Query12ParentSuccessor.Origin

/-! Three original-six arrows removed by the short Eleven filter inside
the ninth-state product. These checks use the exact saved tables and origin
IDs. They do not assert that the earlier conditional contract is false,
and they do not perform any linked-support search. -/
namespace UniformSixRelaxationProbe.Query12ParentSuccessor.ShortFilterCuts

open OriginalSeedQuery12Successor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def Cut (s : Original) : Prop :=
  (917 : Original) ∈ SavedSixSuccessorTables.S.outgoing s ∧
  EvenStart s ∧
  ElevenHit (edgePorts s 917 0) ∧
  (SavedQuery13ProductCoverage.parentOutgoing
    (OriginalSeedQuery12History.parent s)).all
      (fun v => decide (UniformSixRelaxationProbe.Query12ParentSuccessor.origin v ≠ (917 : Original))) = true

instance (s : Original) : Decidable (Cut s) := by
  unfold Cut EvenStart ElevenHit
  infer_instance

private theorem cut385 : Cut 385 := by decide +kernel
private theorem cut471 : Cut 471 := by decide +kernel
private theorem cut557 : Cut 557 := by decide +kernel

theorem three_original_cuts : Cut 385 ∧ Cut 471 ∧ Cut 557 :=
  ⟨cut385,cut471,cut557⟩

theorem target_absent (s : Original) (h : Cut s)
    (v : SavedQuery13ProductCoverage.ParentId)
    (hv : v ∈ SavedQuery13ProductCoverage.parentOutgoing
      (OriginalSeedQuery12History.parent s)) :
    UniformSixRelaxationProbe.Query12ParentSuccessor.origin v ≠ (917 : Original) := by
  exact of_decide_eq_true (List.all_eq_true.mp h.2.2.2 v hv)

#print axioms three_original_cuts
#print axioms target_absent
end UniformSixRelaxationProbe.Query12ParentSuccessor.ShortFilterCuts
