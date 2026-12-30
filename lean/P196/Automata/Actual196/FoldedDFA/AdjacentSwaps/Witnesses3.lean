import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Core

/-! Concrete arithmetic paths for the adjacent swap obstructions. -/
namespace Fusion196.AdjacentSwaps
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem pair04_15_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8,9,9]) 15) 4 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8,9,9]) 4) 15 :=
  distinguish B raw rb pass [8,9,9] 15 4 ⟨[4], none⟩
    [⟨[16,18,18,9,10,9], none⟩,
     ⟨[7,16,18,9,1,1], some 0⟩,
     ⟨[15,13,17,9,3,2], some 0⟩,
     ⟨[6,10,12,7,13,5,2], none⟩,
     ⟨[13,1,5,16,6,11,4], none⟩,
     ⟨[4,5,6,12,13,8,6], some 8⟩,
     ⟨[8,10,13,5,7,17,12], some 16⟩,
     ⟨[17,1,7,11,15,15,6], some 14⟩,
     ⟨[8,9,8,9,8,12,12,11], none⟩,
     ⟨[16,18,16,18,17,5,6,4], none⟩,
     ⟨[7,16,16,16,17,13,11,10], some 8⟩,
     ⟨[15,13,14,14,16,8,4,1], some 18⟩,
     ⟨[6,10,9,10,12,15,12,5,10], none⟩,
     ⟨[13,1,0,2,6,12,5,12,1], none⟩,
     ⟨[4,5,1,2,8,9,8,8,4], some 2⟩] (by decide +kernel) (by decide +kernel)

theorem pair04_15 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 4 15 := by
  intro h
  exact pair04_15_ordered B raw rb pass ((h _).symm)

theorem pair04_16_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [16]) 16) 4 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [16]) 4) 16 :=
  distinguish B raw rb pass [16] 16 4 ⟨[13,6,9,2,7], none⟩
    [⟨[7,11,11,11,10,15,11,9], some 14⟩,
     ⟨[15,3,4,4,2,12,4,0], some 10⟩,
     ⟨[6,9,7,8,6,5,7,4,1], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair04_16 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 4 16 := by
  intro h
  exact pair04_16_ordered B raw rb pass ((h _).symm)

theorem pair05_06_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [17,4,11,1,9]) 6) 5 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [17,4,11,1,9]) 5) 6 :=
  distinguish B raw rb pass [17,4,11,1,9] 6 5 ⟨[13,10,6,18,18], none⟩
    [⟨[8,12,6,3,10,14,11,10,5,7,15,18], some 18⟩,
     ⟨[17,4,13,7,1,10,4,1,11,15,11,18], some 18⟩,
     ⟨[8,12,8,11,8,2,5,5,3,8,8,11,18], none⟩,
     ⟨[17,4,18,2,17,4,10,10,6,16,17,3,18], none⟩,
     ⟨[8,12,13,11,10,12,5,2,7,13,15,11,12], some 18⟩,
     ⟨[17,5,8,4,2,5,11,4,15,7,12,4,6], some 18⟩,
     ⟨[8,13,13,12,6,7,7,6,10,13,10,7,10,15], none⟩,
     ⟨[17,7,8,5,13,14,14,13,1,8,1,16,1,12], none⟩,
     ⟨[8,15,15,13,9,9,10,9,5,9,9,8,8,4], some 6⟩,
     ⟨[17,11,12,8,0,0,1,9,11,18,18,16,16,8], some 12⟩,
     ⟨[8,10,5,11,8,0,1,11,1,11,18,16,14,15,11], none⟩,
     ⟨[17,0,12,2,17,0,3,2,4,3,18,14,10,12,4], none⟩,
     ⟨[8,8,3,5,10,8,3,5,6,7,12,14,6,4,7], some 8⟩,
     ⟨[16,16,6,11,0,17,6,10,12,15,5,9,13,8,14], some 16⟩,
     ⟨[7,14,13,8,2,8,14,7,4,9,11,15,3,12,13,12], none⟩,
     ⟨[15,9,7,17,4,17,8,15,9,9,3,11,8,5,8,6], none⟩,
     ⟨[6,5,17,15,12,12,16,14,5,9,13,5,10,13,13,14], some 12⟩,
     ⟨[12,11,15,12,6,6,14,9,12,9,6,12,1,8,8,10], some 6⟩,
     ⟨[3,5,8,9,9,12,11,5,3,2,16,9,4,9,16,9,7], none⟩,
     ⟨[6,10,17,9,9,5,3,11,6,5,12,9,10,9,12,9,15], none⟩,
     ⟨[13,1,15,9,9,11,7,2,13,11,5,0,2,0,6,0,12], none⟩,
     ⟨[4,5,7,6,0,2,9,9,6,6,7,5,2,2,6,6,3], some 6⟩] (by decide +kernel) (by decide +kernel)

theorem pair05_06 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 5 6 := by
  intro h
  exact pair05_06_ordered B raw rb pass ((h _).symm)

theorem pair05_10_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 5) 10 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 10) 5 :=
  distinguish B raw rb pass [] 5 10 ⟨[7,4], none⟩
    [⟨[1,6,12,11], some 8⟩,
     ⟨[2,13,5,3], some 18⟩,
     ⟨[5,6,11,7], some 16⟩,
     ⟨[10,13,2,16], some 12⟩,
     ⟨[1,5,6,9,10], none⟩,
     ⟨[2,10,13,9,1], none⟩,
     ⟨[5,1,7,9,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair05_10 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 5 10 := by
  intro h
  exact pair05_10_ordered B raw rb pass (h _)

theorem pair06_09_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6,11]) 9) 6 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6,11]) 6) 9 :=
  distinguish B raw rb pass [6,11] 9 6 ⟨[16,2,10,7,1], some 10⟩
    [⟨[13,2,14,9,12,6,0,15,3], some 0⟩,
     ⟨[4,6,7,5,3,9,6,6,9,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair06_09 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 6 9 := by
  intro h
  exact pair06_09_ordered B raw rb pass ((h _).symm)

theorem pair06_10_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 10) 6 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 6) 10 :=
  distinguish B raw rb pass [] 10 6 ⟨[14], some 14⟩
    [⟨[13,1,10], some 10⟩,
     ⟨[4,5,2,2], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair06_10 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 6 10 := by
  intro h
  exact pair06_10_ordered B raw rb pass ((h _).symm)

end Fusion196.AdjacentSwaps
