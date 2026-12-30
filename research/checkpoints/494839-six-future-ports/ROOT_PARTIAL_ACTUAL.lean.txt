import P196.W20ScalarT240.Terminal69SixSeventhFuturePortsAlgebra
import P196.W20ScalarT240.Terminal69SixSeventhColumnRefinedActual

namespace W20ScalarT240.Terminal69SixSeventhFuturePorts
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
abbrev Q := Terminal69SixSeventhColumnRefined.Q
abbrev H := Terminal69SixSeventhColumnRefined.H

theorem profile_high_gate
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (u70e v71e w72e t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (old : Terminal69SixSeventhColumnRefined.LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77) :
    (v75+J75.val)/10=1 →
      (F77 (F76 v75 J75.val) J76.val+J77.val)/10=0 := by
  intro one
  have vone : V75.val=1 := old.link75.trans one
  have ten : v77=10 := by simpa only [vone] using old.incoming.2.2.2.2.2
  have bzero := Terminal69EightSeventhSeventeenFuture.flow_ten_zero
    v77 v78 v79 z0 B77.val C78.val D79.val ten old.prior.prior.prior.selected
  have gate := old.link77.symm.trans bzero
  rw [old.image76_high vone,old.image75] at gate
  exact gate


theorem profile_late_port
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (u70e v71e w72e t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (old : Terminal69SixSeventhColumnRefined.LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77)
    (hv : 9≤v71e ∧ v71e≤13) :
    LatePort v71e J71.val J72.val J73.val w72e t73 u74 v75 := by
  have teq : t73=phase73 v71e J71.val J72.val := by
    rw [old.image72,old.image71]
    rfl
  have ueq : u74=phase74 v71e J71.val J72.val J73.val := by
    rw [old.image73,teq]
    rfl
  have peq : v75=phase75 v71e J71.val J72.val J73.val J74.val := by
    rw [old.image74,ueq]
    rfl
  have highgate := profile_high_gate width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77 old
  have agate : (t73+J73.val)/10=1 := old.link73.symm.trans old.incoming.2.1
  have gate : LateGate v71e J71.val J72.val J73.val J74.val
      J75.val J76.val J77.val := by
    unfold LateGate
    rw [←teq,←peq]
    exact ⟨old.link71,agate,highgate⟩
  have ans := late_port v71e J71 J72 J73 J74 J75 J76 J77 hv gate
  simpa only [←old.image71,←teq,←ueq,←peq] using ans


end W20ScalarT240.Terminal69SixSeventhFuturePorts
