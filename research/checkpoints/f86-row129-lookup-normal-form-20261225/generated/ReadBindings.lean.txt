import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadData
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase129
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase130
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Periods

namespace PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadBindings
open ReadNormalForm ReadData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/- These are genuine kernel obligations, not hash assumptions. The potentially
large representation equalities are isolated from every physical check.
All declarations are UNCOMPILED until the official gate accepts them. -/

theorem source_binding : sourceTree.toList=Phase129.entries.toList := by rfl
theorem target_binding : targetTree.toList=Phase130.entries.toList := by rfl
theorem period_binding : periodTree.toList=periodEntries.toList := by rfl

theorem source_size : Phase129.entries.size=1473 := by rfl
theorem target_size : Phase130.entries.size=12086 := by rfl
theorem period_size : periodEntries.size=1405 := by rfl

theorem source_get (i : Nat) : sourceTree.get? i=Phase129.entries[i]? :=
  ReadTree.get_eq_array sourceTree Phase129.entries source_binding i
theorem target_get (i : Nat) : targetTree.get? i=Phase130.entries[i]? :=
  ReadTree.get_eq_array targetTree Phase130.entries target_binding i
theorem period_get (i : Nat) : periodTree.get? i=periodEntries[i]? :=
  ReadTree.get_eq_array periodTree periodEntries period_binding i

def sourceLabel (key : Nat) : Option Label :=
  findLabelRead sourceTree.get? key 32 0 1473
def targetLabel (key : Nat) : Option Label :=
  findLabelRead targetTree.get? key 32 0 12086
def periodValue (key : Nat) : Nat :=
  (findPeriodRead periodTree.get? key 32 0 1405).getD 1

theorem sourceLabel_eq (key : Nat) :
    sourceLabel key=findLabel Phase129.entries key 32 0 Phase129.entries.size := by
  rw [source_size]
  exact findLabelRead_eq Phase129.entries sourceTree.get? source_get key 32 0 1473
theorem targetLabel_eq (key : Nat) :
    targetLabel key=findLabel Phase130.entries key 32 0 Phase130.entries.size := by
  rw [target_size]
  exact findLabelRead_eq Phase130.entries targetTree.get? target_get key 32 0 12086
theorem periodValue_eq (key : Nat) :
    periodValue key=(findPeriod periodEntries key 32 0 periodEntries.size).getD 1 := by
  rw [period_size]
  exact congrArg (fun v : Option Nat => v.getD 1)
    (findPeriodRead_eq periodEntries periodTree.get? period_get key 32 0 1405)

#print axioms source_binding
#print axioms target_binding
#print axioms period_binding
#print axioms sourceLabel_eq
#print axioms targetLabel_eq
#print axioms periodValue_eq
end PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadBindings
