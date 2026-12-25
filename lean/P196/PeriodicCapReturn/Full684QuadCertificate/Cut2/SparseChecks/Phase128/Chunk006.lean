import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context

namespace PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk006
open PeriodicCapReturn.Full684QuadCertificate
open PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128
open PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

private theorem checked_leaf_048 :
    leaf_048.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_049 :
    leaf_049.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_050 :
    leaf_050.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_051 :
    leaf_051.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_052 :
    leaf_052.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_053 :
    leaf_053.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_054 :
    leaf_054.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_055 :
    leaf_055.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_node_042 :
    node_042.toList.all entryCheck=true := by
  change (leaf_048.toList ++ leaf_049.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_048,checked_leaf_049⟩

private theorem checked_node_043 :
    node_043.toList.all entryCheck=true := by
  change (leaf_050.toList ++ leaf_051.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_050,checked_leaf_051⟩

private theorem checked_node_044 :
    node_044.toList.all entryCheck=true := by
  change (node_042.toList ++ node_043.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_042,checked_node_043⟩

private theorem checked_node_045 :
    node_045.toList.all entryCheck=true := by
  change (leaf_052.toList ++ leaf_053.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_052,checked_leaf_053⟩

private theorem checked_node_046 :
    node_046.toList.all entryCheck=true := by
  change (leaf_054.toList ++ leaf_055.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_054,checked_leaf_055⟩

private theorem checked_node_047 :
    node_047.toList.all entryCheck=true := by
  change (node_045.toList ++ node_046.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_045,checked_node_046⟩

private theorem checked_node_048 :
    node_048.toList.all entryCheck=true := by
  change (node_044.toList ++ node_047.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_044,checked_node_047⟩

theorem checked : chunk_006.toList.all entryCheck=true :=
  checked_node_048

#print axioms checked
end PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk006
