import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Context

namespace PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk008
open PeriodicCapReturn.Full684QuadCertificate
open PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128
open PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

private theorem checked_leaf_064 :
    leaf_064.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_065 :
    leaf_065.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_leaf_066 :
    leaf_066.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_node_056 :
    node_056.toList.all entryCheck=true := by
  change (leaf_065.toList ++ leaf_066.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_065,checked_leaf_066⟩

private theorem checked_node_057 :
    node_057.toList.all entryCheck=true := by
  change (leaf_064.toList ++ node_056.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_leaf_064,checked_node_056⟩

theorem checked : chunk_008.toList.all entryCheck=true :=
  checked_node_057

#print axioms checked
end PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk008
