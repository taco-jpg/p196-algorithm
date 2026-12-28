import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Core

/-! Concrete arithmetic paths for the adjacent swap obstructions. -/
namespace Fusion196.AdjacentSwaps
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem pair06_13_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 6) 13 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 13) 6 :=
  distinguish B raw rb pass [] 6 13 ⟨[], none⟩
    [⟨[4,10], some 12⟩,
     ⟨[9,1], some 6⟩] (by decide +kernel) (by decide +kernel)

theorem pair06_13 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 6 13 := by
  intro h
  exact pair06_13_ordered B raw rb pass (h _)

theorem pair06_14_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [10]) 6) 14 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [10]) 14) 6 :=
  distinguish B raw rb pass [10] 6 14 ⟨[], some 14⟩
    [⟨[1,6,11,11], none⟩,
     ⟨[2,13,3,4], none⟩,
     ⟨[5,6,7,8], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair06_14 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 6 14 := by
  intro h
  exact pair06_14_ordered B raw rb pass (h _)

theorem pair06_16_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6,11,9]) 6) 16 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6,11,9]) 16) 6 :=
  distinguish B raw rb pass [6,11,9] 6 16 ⟨[2,10,7,1], some 10⟩
    [⟨[13,3,0,13,13,5,0,15,3], some 0⟩,
     ⟨[4,7,3,4,8,9,5,6,9,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair06_16 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 6 16 := by
  intro h
  exact pair06_16_ordered B raw rb pass (h _)

theorem pair07_13_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 13) 7 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 7) 13 :=
  distinguish B raw rb pass [] 13 7 ⟨[], none⟩
    [⟨[15,7], none⟩,
     ⟨[6,13], some 14⟩,
     ⟨[13,7], some 10⟩,
     ⟨[4,11,8], none⟩,
     ⟨[9,2,17], none⟩,
     ⟨[18,5,15], none⟩,
     ⟨[9,14,11], some 12⟩,
     ⟨[10,4,7,5], none⟩,
     ⟨[1,5,11,12], some 10⟩,
     ⟨[2,11,3,6], some 2⟩,
     ⟨[5,2,7,12], some 4⟩,
     ⟨[10,4,15,4], some 10⟩,
     ⟨[1,5,10,10,5], none⟩,
     ⟨[2,11,1,1,11], none⟩,
     ⟨[5,2,3,3,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair07_13 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 7 13 := by
  intro h
  exact pair07_13_ordered B raw rb pass ((h _).symm)

theorem pair07_14_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [7]) 14) 7 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [7]) 7) 14 :=
  distinguish B raw rb pass [7] 14 7 ⟨[2,3,9,13], none⟩
    [⟨[14,15,8,5,7,9,7], none⟩,
     ⟨[5,11,14,13,12,16,16], some 14⟩,
     ⟨[11,3,10,8,6,14,14], some 10⟩,
     ⟨[2,5,4,9,14,11,10,6], none⟩,
     ⟨[4,10,9,9,9,4,1,13], none⟩,
     ⟨[9,0,9,9,9,9,3,7], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair07_14 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 7 14 := by
  intro h
  exact pair07_14_ordered B raw rb pass ((h _).symm)

theorem pair07_16_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [9]) 16) 7 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [9]) 7) 16 :=
  distinguish B raw rb pass [9] 16 7 ⟨[], none⟩
    [⟨[18,15,13], none⟩,
     ⟨[9,15,10], some 8⟩,
     ⟨[10,5,7,9], none⟩,
     ⟨[1,6,12,16], some 18⟩,
     ⟨[2,13,5,14], some 18⟩,
     ⟨[5,6,12,9], some 18⟩,
     ⟨[10,13,5,0], some 18⟩,
     ⟨[1,5,9,5,9], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair07_16 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 7 16 := by
  intro h
  exact pair07_16_ordered B raw rb pass ((h _).symm)

end Fusion196.AdjacentSwaps
