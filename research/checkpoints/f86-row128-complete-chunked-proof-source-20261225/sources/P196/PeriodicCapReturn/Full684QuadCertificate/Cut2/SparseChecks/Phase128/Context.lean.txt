import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadBindings
import P196.PeriodicCapReturn.Full684QuadCertificate.SparseCoverage

namespace PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128
open PeriodicCapReturn.Full684QuadCertificate
open PeriodicCapReturn.Full684QuadCertificate.Cut2
open PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadNormalForm
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def localRows : Nat → Array SparseEntry
  | 128 => PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries
  | 129 => PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase129.entries
  | _ => #[]

def localCertificate : Certificate :=
  sparseCertificate localRows PeriodicCapReturn.Full684QuadCertificate.Cut2.periodEntries

theorem source_binding :
    PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree.toList=PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries.toList := by
  have harray : PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries = PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree.toList.toArray := rfl
  exact (List.toList_toArray (as:=PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree.toList)).symm.trans
    (congrArg Array.toList harray).symm

theorem source_size : PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries.size=2123 := by
  have harray : PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries = PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree.toList.toArray := rfl
  calc
    PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries.size = PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree.toList.toArray.size := congrArg Array.size harray
    _ = PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree.toList.length := List.size_toArray
    _ = 2123 := ReadTree.length_toList PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree

theorem source_get (i : Nat) :
    PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree.get? i=PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries[i]? :=
  ReadTree.get_eq_array PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries source_binding i

def sourceLabel128 (key : Nat) : Option Label :=
  findLabelRead PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree.get? key 32 0 2123

theorem sourceLabel128_eq (key : Nat) :
    sourceLabel128 key=findLabel PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries key 32 0 PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries.size := by
  rw [source_size]
  exact findLabelRead_eq PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128.entries PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree.get? source_get key 32 0 2123

def entryCheck (e : SparseEntry) : Bool :=
  nodeAtB localCertificate 2 128 (SparseCoverage.unpackedCode e.code)

theorem source_label (A : List Nat) :
    localCertificate.label 128 A =
      (if A.length=4 then sourceLabel128 (packedCode A) else none) := by
  simp only [localCertificate,sparseCertificate,localRows,sourceLabel128_eq]

theorem target_label (A : List Nat) :
    localCertificate.label 129 A =
      (if A.length=4 then ReadBindings.sourceLabel (packedCode A) else none) := by
  simp only [localCertificate,sparseCertificate,localRows,ReadBindings.sourceLabel_eq]

theorem period_value (r : Nat) :
    localCertificate.period r=ReadBindings.periodValue r := by
  simp only [localCertificate,sparseCertificate,ReadBindings.periodValue_eq]

theorem next_phase : (128+1)%228=129 := rfl

end PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128
