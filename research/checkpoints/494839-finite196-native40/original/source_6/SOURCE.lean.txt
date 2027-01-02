import P196.OriginalMotifGeometricValue
import P196.OriginalMotifScalarRightBirthSign
import P196.OriginalMotifCarryBudget

/-! SOURCE_ONLY_UNCOMPILED. Exact scalar suffix countermodel. Original loop,
suffix, Terminal, full output, true center and positive stock are retained.
No outer prefixPath, full MotifEdge cycle or original196 ancestry is supplied. -/
namespace P196.OriginalMotifScalarSuffixCycleCountermodel
open Agent107.FoldedTransducer
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifCarryBudget
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Actual right-side edge conditions; no outer prefix or left layout. -/
def SuffixEdge (a b : Frame) (growth gain : Nat) : Prop :=
  growth ≤ 1 ∧
  ∃ (s t : State) (Y : List Nat),
    s.overflow = growth ∧
    PairPath s a.motif b.motif s ∧
    PairPath s a.right Y t ∧ Terminal t a.center ∧
    Y ++ (terminalExtra t a.center).toList =
      motifPower b.motif gain ++ b.right ∧
    terminalCenter t a.center = b.center

private def cycleFrame (j : Nat) : Frame :=
  match j % 10 with
  | 0 => (⟨[], [12], [12, 9, 3], none⟩ : Frame)
  | 1 => (⟨[], [6], [6, 2, 13], (some 6)⟩ : Frame)
  | 2 => (⟨[], [12], [12, 5, 6], (some 14)⟩ : Frame)
  | 3 => (⟨[], [6], [6, 8, 11, 11], none⟩ : Frame)
  | 4 => (⟨[], [12], [12, 17, 3, 4], none⟩ : Frame)
  | 5 => (⟨[], [6], [6, 15, 7, 8], none⟩ : Frame)
  | 6 => (⟨[], [12], [12, 12, 13, 15], (some 16)⟩ : Frame)
  | 7 => (⟨[], [6], [6, 6, 8, 12], (some 14)⟩ : Frame)
  | 8 => (⟨[], [12], [12, 12, 17, 5], (some 10)⟩ : Frame)
  | _ => (⟨[], [6], [6, 6, 15, 12], (some 0)⟩ : Frame)

private def cycleGrowth (j : Nat) : Nat :=
  [1, 0, 1, 0, 0, 1, 0, 0, 0, 1].getD (j % 10) 0

private def cycleGain (j : Nat) : Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 2].getD (j % 10) 0

private theorem cycle_edge_0 :
    SuffixEdge (⟨[], [12], [12, 9, 3], none⟩ : Frame) (⟨[], [6], [6, 2, 13], (some 6)⟩ : Frame) 1 0 := by
  refine ⟨by decide, (⟨1, 1, 1, 3, true⟩ : State), (⟨1, 0, 0, 3, true⟩ : State), [6, 2, 13], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨1, 1, 1, 3, true⟩ : State)) (by decide) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨1, 1, 0, 2, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 1, 0, 9, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 0, 0, 3, true⟩ : State)) (by decide) (PairPath.nil (⟨1, 0, 0, 3, true⟩ : State)))))

private theorem cycle_edge_1 :
    SuffixEdge (⟨[], [6], [6, 2, 13], (some 6)⟩ : Frame) (⟨[], [12], [12, 5, 6], (some 14)⟩ : Frame) 0 0 := by
  refine ⟨by decide, (⟨0, 0, 0, -1, true⟩ : State), (⟨0, 1, 0, -1, true⟩ : State), [12, 5, 6], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨0, 0, 0, -1, true⟩ : State)) (by decide) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨0, 0, 0, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 0, 1, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 1, 0, -1, true⟩ : State)) (by decide) (PairPath.nil (⟨0, 1, 0, -1, true⟩ : State)))))

private theorem cycle_edge_2 :
    SuffixEdge (⟨[], [12], [12, 5, 6], (some 14)⟩ : Frame) (⟨[], [6], [6, 8, 11, 11], none⟩ : Frame) 1 0 := by
  refine ⟨by decide, (⟨1, 1, 1, 3, true⟩ : State), (⟨1, 0, 1, 7, true⟩ : State), [6, 8, 11], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨1, 1, 1, 3, true⟩ : State)) (by decide) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨1, 1, 0, 2, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 0, 0, 5, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 0, 1, 7, true⟩ : State)) (by decide) (PairPath.nil (⟨1, 0, 1, 7, true⟩ : State)))))

private theorem cycle_edge_3 :
    SuffixEdge (⟨[], [6], [6, 8, 11, 11], none⟩ : Frame) (⟨[], [12], [12, 17, 3, 4], none⟩ : Frame) 0 0 := by
  refine ⟨by decide, (⟨0, 0, 0, -1, true⟩ : State), (⟨0, 1, 1, -1, true⟩ : State), [12, 17, 3, 4], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨0, 0, 0, -1, true⟩ : State)) (by decide) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨0, 0, 0, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 0, 1, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide) (PairPath.nil (⟨0, 1, 1, -1, true⟩ : State))))))

private theorem cycle_edge_4 :
    SuffixEdge (⟨[], [12], [12, 17, 3, 4], none⟩ : Frame) (⟨[], [6], [6, 15, 7, 8], none⟩ : Frame) 0 0 := by
  refine ⟨by decide, (⟨0, 1, 1, -1, true⟩ : State), (⟨0, 0, 0, -1, true⟩ : State), [6, 15, 7, 8], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide : Transition (⟨0, 1, 1, -1, true⟩ : State) 12 (⟨0, 1, 1, -1, true⟩ : State)) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 1, 0, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 0, 0, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 0, 0, -1, true⟩ : State)) (by decide) (PairPath.nil (⟨0, 0, 0, -1, true⟩ : State))))))

private theorem cycle_edge_5 :
    SuffixEdge (⟨[], [6], [6, 15, 7, 8], none⟩ : Frame) (⟨[], [12], [12, 12, 13, 15], (some 16)⟩ : Frame) 1 0 := by
  refine ⟨by decide, (⟨1, 0, 0, 6, true⟩ : State), (⟨1, 0, 0, 8, true⟩ : State), [12, 12, 13, 15], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨1, 0, 0, 6, true⟩ : State)) (by decide) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨1, 0, 1, 7, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 1, 0, 5, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 0, 0, 7, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 0, 0, 8, true⟩ : State)) (by decide) (PairPath.nil (⟨1, 0, 0, 8, true⟩ : State))))))

private theorem cycle_edge_6 :
    SuffixEdge (⟨[], [12], [12, 12, 13, 15], (some 16)⟩ : Frame) (⟨[], [6], [6, 6, 8, 12], (some 14)⟩ : Frame) 0 0 := by
  refine ⟨by decide, (⟨0, 1, 1, -1, true⟩ : State), (⟨0, 1, 1, -1, true⟩ : State), [6, 6, 8, 12], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide : Transition (⟨0, 1, 1, -1, true⟩ : State) 12 (⟨0, 1, 1, -1, true⟩ : State)) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide) (PairPath.nil (⟨0, 1, 1, -1, true⟩ : State))))))

private theorem cycle_edge_7 :
    SuffixEdge (⟨[], [6], [6, 6, 8, 12], (some 14)⟩ : Frame) (⟨[], [12], [12, 12, 17, 5], (some 10)⟩ : Frame) 0 0 := by
  refine ⟨by decide, (⟨0, 0, 0, -1, true⟩ : State), (⟨0, 1, 1, -1, true⟩ : State), [12, 12, 17, 5], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨0, 0, 0, -1, true⟩ : State)) (by decide) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨0, 0, 0, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 0, 0, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 0, 1, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide) (PairPath.nil (⟨0, 1, 1, -1, true⟩ : State))))))

private theorem cycle_edge_8 :
    SuffixEdge (⟨[], [12], [12, 12, 17, 5], (some 10)⟩ : Frame) (⟨[], [6], [6, 6, 15, 12], (some 0)⟩ : Frame) 0 0 := by
  refine ⟨by decide, (⟨0, 1, 1, -1, true⟩ : State), (⟨0, 0, 1, -1, true⟩ : State), [6, 6, 15, 12], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide : Transition (⟨0, 1, 1, -1, true⟩ : State) 12 (⟨0, 1, 1, -1, true⟩ : State)) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 1, 1, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 1, 0, -1, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨0, 0, 1, -1, true⟩ : State)) (by decide) (PairPath.nil (⟨0, 0, 1, -1, true⟩ : State))))))

private theorem cycle_edge_9 :
    SuffixEdge (⟨[], [6], [6, 6, 15, 12], (some 0)⟩ : Frame) (⟨[], [12], [12, 9, 3], none⟩ : Frame) 1 2 := by
  refine ⟨by decide, (⟨1, 0, 0, 6, true⟩ : State), (⟨1, 1, 0, 2, true⟩ : State), [12, 12, 12, 9], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨1, 0, 0, 6, true⟩ : State)) (by decide) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨1, 0, 0, 6, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 0, 1, 7, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 1, 1, 6, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 1, 0, 2, true⟩ : State)) (by decide) (PairPath.nil (⟨1, 1, 0, 2, true⟩ : State))))))

private theorem entry_edge_0 :
    SuffixEdge (⟨[], [6], [6], (some 12)⟩ : Frame) (⟨[], [12], [12, 9], none⟩ : Frame) 1 0 := by
  refine ⟨by decide, (⟨1, 0, 0, 6, true⟩ : State), (⟨1, 0, 1, 7, true⟩ : State), [12], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨1, 0, 0, 6, true⟩ : State)) (by decide) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨1, 0, 1, 7, true⟩ : State)) (by decide) (PairPath.nil (⟨1, 0, 1, 7, true⟩ : State)))

private theorem entry_edge_1 :
    SuffixEdge (⟨[], [12], [12, 9], none⟩ : Frame) (⟨[], [6], [6, 3], (some 0)⟩ : Frame) 1 0 := by
  refine ⟨by decide, (⟨1, 1, 1, 3, true⟩ : State), (⟨1, 1, 1, 0, true⟩ : State), [6, 3], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨1, 1, 1, 3, true⟩ : State)) (by decide) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨1, 1, 1, 3, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 1, 1, 0, true⟩ : State)) (by decide) (PairPath.nil (⟨1, 1, 1, 0, true⟩ : State))))

private theorem entry_edge_2 :
    SuffixEdge (⟨[], [6], [6, 3], (some 0)⟩ : Frame) (⟨[], [12], [12, 9, 3], none⟩ : Frame) 1 0 := by
  refine ⟨by decide, (⟨1, 0, 0, 6, true⟩ : State), (⟨1, 0, 0, 3, true⟩ : State), [12, 9], rfl, ?_, ?_, by decide, by decide, by decide⟩
  · exact PairPath.cons (t := (⟨1, 0, 0, 6, true⟩ : State)) (by decide) (PairPath.nil _)
  · exact (PairPath.cons (t := (⟨1, 0, 0, 6, true⟩ : State)) (by decide) (PairPath.cons (t := (⟨1, 0, 0, 3, true⟩ : State)) (by decide) (PairPath.nil (⟨1, 0, 0, 3, true⟩ : State))))

private theorem cycle_edges (j : Nat) (hj : j < 10) :
    SuffixEdge (cycleFrame j) (cycleFrame (j+1)) (cycleGrowth j) (cycleGain j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cycle_edge_0
  · exact cycle_edge_1
  · exact cycle_edge_2
  · exact cycle_edge_3
  · exact cycle_edge_4
  · exact cycle_edge_5
  · exact cycle_edge_6
  · exact cycle_edge_7
  · exact cycle_edge_8
  · exact cycle_edge_9

private theorem cycle_stock_defect (j : Nat) (hj : j < 10) :
    (cycleFrame j).left = [] ∧
    ((cycleFrame j).motif = [6] ∨ (cycleFrame j).motif = [12]) ∧
    0 < frontStock ((cycleFrame j).motif.getD 0 0) (cycleFrame j).right ∧
    centralDefect (cycleFrame j) ≠ 0 := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem remaining_empty_contact_suffix_cycle :
    ∃ (f : Nat → Frame) (g d : Nat → Nat),
    f 0 = (⟨[], [12], [12, 9, 3], none⟩ : Frame) ∧
    f 10 = f 0 ∧
    (∀ j, j < 10 → SuffixEdge (f j) (f (j+1)) (g j) (d j)) ∧
    (∀ j, j < 10 →
      (f j).left = [] ∧
      ((f j).motif = [6] ∨ (f j).motif = [12]) ∧
      0 < frontStock ((f j).motif.getD 0 0) (f j).right ∧
      centralDefect (f j) ≠ 0) ∧
    prefixSum g 10 = 4 ∧ prefixSum d 10 = 2 ∧
    SuffixEdge (⟨[], [6], [6], (some 12)⟩ : Frame) (⟨[], [12], [12, 9], none⟩ : Frame) 1 0 ∧
    SuffixEdge (⟨[], [12], [12, 9], none⟩ : Frame) (⟨[], [6], [6, 3], (some 0)⟩ : Frame) 1 0 ∧
    SuffixEdge (⟨[], [6], [6, 3], (some 0)⟩ : Frame) (f 0) 1 0 := by
  refine ⟨cycleFrame, cycleGrowth, cycleGain, rfl, rfl,
    cycle_edges, cycle_stock_defect, ?_, ?_, entry_edge_0, entry_edge_1, ?_⟩
  · decide
  · decide
  · exact entry_edge_2

#print axioms P196.OriginalMotifScalarSuffixCycleCountermodel.SuffixEdge
#print axioms P196.OriginalMotifScalarSuffixCycleCountermodel.remaining_empty_contact_suffix_cycle

end P196.OriginalMotifScalarSuffixCycleCountermodel
