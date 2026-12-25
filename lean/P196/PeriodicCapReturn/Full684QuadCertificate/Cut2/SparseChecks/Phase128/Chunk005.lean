import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context

namespace PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk005
open PeriodicCapReturn.Full684QuadCertificate
open PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128
open PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

private theorem checked_leaf_040 :
    leaf_040.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_041 :
    leaf_041.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_042 :
    leaf_042.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_043 :
    leaf_043.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_044 :
    leaf_044.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_045 :
    leaf_045.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_046 :
    leaf_046.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_047 :
    leaf_047.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_node_035 :
    node_035.toList.all entryCheck=true := by
  change (leaf_040.toList ++ leaf_041.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_040,checked_leaf_041⟩

private theorem checked_node_036 :
    node_036.toList.all entryCheck=true := by
  change (leaf_042.toList ++ leaf_043.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_042,checked_leaf_043⟩

private theorem checked_node_037 :
    node_037.toList.all entryCheck=true := by
  change (node_035.toList ++ node_036.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_035,checked_node_036⟩

private theorem checked_node_038 :
    node_038.toList.all entryCheck=true := by
  change (leaf_044.toList ++ leaf_045.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_044,checked_leaf_045⟩

private theorem checked_node_039 :
    node_039.toList.all entryCheck=true := by
  change (leaf_046.toList ++ leaf_047.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_046,checked_leaf_047⟩

private theorem checked_node_040 :
    node_040.toList.all entryCheck=true := by
  change (node_038.toList ++ node_039.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_038,checked_node_039⟩

private theorem checked_node_041 :
    node_041.toList.all entryCheck=true := by
  change (node_037.toList ++ node_040.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_037,checked_node_040⟩

theorem checked : chunk_005.toList.all entryCheck=true :=
  checked_node_041

#print axioms checked
end PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk005
