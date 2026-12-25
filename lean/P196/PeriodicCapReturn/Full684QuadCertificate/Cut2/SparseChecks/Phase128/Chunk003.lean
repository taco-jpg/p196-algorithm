import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context

namespace PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk003
open PeriodicCapReturn.Full684QuadCertificate
open PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128
open PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

private theorem checked_leaf_024 :
    leaf_024.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_025 :
    leaf_025.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_026 :
    leaf_026.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_027 :
    leaf_027.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_028 :
    leaf_028.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_029 :
    leaf_029.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_030 :
    leaf_030.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_031 :
    leaf_031.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_node_021 :
    node_021.toList.all entryCheck=true := by
  change (leaf_024.toList ++ leaf_025.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_024,checked_leaf_025⟩

private theorem checked_node_022 :
    node_022.toList.all entryCheck=true := by
  change (leaf_026.toList ++ leaf_027.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_026,checked_leaf_027⟩

private theorem checked_node_023 :
    node_023.toList.all entryCheck=true := by
  change (node_021.toList ++ node_022.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_021,checked_node_022⟩

private theorem checked_node_024 :
    node_024.toList.all entryCheck=true := by
  change (leaf_028.toList ++ leaf_029.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_028,checked_leaf_029⟩

private theorem checked_node_025 :
    node_025.toList.all entryCheck=true := by
  change (leaf_030.toList ++ leaf_031.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_030,checked_leaf_031⟩

private theorem checked_node_026 :
    node_026.toList.all entryCheck=true := by
  change (node_024.toList ++ node_025.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_024,checked_node_025⟩

private theorem checked_node_027 :
    node_027.toList.all entryCheck=true := by
  change (node_023.toList ++ node_026.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_023,checked_node_026⟩

theorem checked : chunk_003.toList.all entryCheck=true :=
  checked_node_027

#print axioms checked
end PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk003
