import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk000
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk001
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk002
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk003
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk004
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk005
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk006
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk007
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.Chunk008

namespace PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128
open PeriodicCapReturn.Full684QuadCertificate
open PeriodicCapReturn.Full684QuadCertificate.Cut2
open PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

private theorem checked_node_058 :
    node_058.toList.all entryCheck=true := by
  change (chunk_000.toList ++ chunk_001.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨Chunk000.checked,Chunk001.checked⟩

private theorem checked_node_059 :
    node_059.toList.all entryCheck=true := by
  change (chunk_002.toList ++ chunk_003.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨Chunk002.checked,Chunk003.checked⟩

private theorem checked_node_060 :
    node_060.toList.all entryCheck=true := by
  change (node_058.toList ++ node_059.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_058,checked_node_059⟩

private theorem checked_node_061 :
    node_061.toList.all entryCheck=true := by
  change (chunk_004.toList ++ chunk_005.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨Chunk004.checked,Chunk005.checked⟩

private theorem checked_node_062 :
    node_062.toList.all entryCheck=true := by
  change (chunk_007.toList ++ chunk_008.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨Chunk007.checked,Chunk008.checked⟩

private theorem checked_node_063 :
    node_063.toList.all entryCheck=true := by
  change (chunk_006.toList ++ node_062.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨Chunk006.checked,checked_node_062⟩

private theorem checked_node_064 :
    node_064.toList.all entryCheck=true := by
  change (node_061.toList ++ node_063.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_061,checked_node_063⟩

private theorem checked_node_065 :
    node_065.toList.all entryCheck=true := by
  change (node_060.toList ++ node_064.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_node_060,checked_node_064⟩

private theorem sparse_row128_checked :
    SparseCoverage.sparseRowB localRows PeriodicCapReturn.Full684QuadCertificate.Cut2.periodEntries 2 128=true := by
  change PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries.all entryCheck=true
  rw [← Array.all_toList]
  rw [← source_binding]
  exact checked_node_065

theorem checked : rowB localCertificate 2 128=true := by
  exact SparseCoverage.rowB_of_sparseRowB localRows
    PeriodicCapReturn.Full684QuadCertificate.Cut2.periodEntries 2 128 sparse_row128_checked

#print axioms checked
end PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128
