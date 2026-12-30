import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Core

/-! Concrete arithmetic paths for the adjacent swap obstructions. -/
namespace Fusion196.AdjacentSwaps
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem pair10_15_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8,12,13,11,10,16,12,10,9]) 10) 15 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8,12,13,11,10,16,12,10,9]) 15) 10 :=
  distinguish B raw rb pass [8,12,13,11,10,16,12,10,9] 10 15 ⟨[11,12], some 18⟩
    [⟨[17,5,8,4,2,14,6,2,0,12,2,4,6], some 18⟩,
     ⟨[8,13,13,12,6,7,11,8,2,3,5,6,10,15], none⟩,
     ⟨[17,7,8,5,13,15,2,17,4,6,10,13,1,12], none⟩,
     ⟨[8,15,15,13,9,10,8,10,12,10,7,5,5,4], some 6⟩,
     ⟨[17,11,12,8,0,1,18,1,6,1,15,10,10,8], some 12⟩,
     ⟨[8,10,5,11,8,1,10,10,7,7,7,7,2,9,11], none⟩,
     ⟨[17,0,12,2,17,3,1,1,15,14,14,14,5,9,3], none⟩,
     ⟨[8,8,3,5,10,11,4,2,7,11,10,10,10,14,12], some 6⟩,
     ⟨[16,16,6,11,1,3,9,4,15,3,2,2,2,10,5], some 14⟩,
     ⟨[7,14,13,8,3,4,12,13,10,9,5,4,4,3,6,10], none⟩,
     ⟨[15,9,7,17,6,9,5,8,1,9,11,8,8,6,13,1], none⟩,
     ⟨[6,5,17,15,14,15,14,13,9,11,1,10,16,14,10,5], some 2⟩,
     ⟨[12,11,15,12,10,12,10,8,0,3,4,1,14,10,1,11], some 4⟩,
     ⟨[3,5,8,9,4,4,4,9,8,3,7,5,6,6,2,3,6], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair10_15 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 10 15 := by
  intro h
  exact pair10_15_ordered B raw rb pass (h _)

theorem pair11_16_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6,14,14,10]) 11) 16 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6,14,14,10]) 16) 11 :=
  distinguish B raw rb pass [6,14,14,10] 11 16 ⟨[16], some 14⟩
    [⟨[13,9,10,2,14,4,14], some 10⟩,
     ⟨[4,4,1,3,7,9,9,6], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair11_16 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 11 16 := by
  intro h
  exact pair11_16_ordered B raw rb pass (h _)

theorem pair11_17_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [4,4,9]) 17) 11 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [4,4,9]) 11) 17 :=
  distinguish B raw rb pass [4,4,9] 17 11 ⟨[11], none⟩
    [⟨[8,9,9,3,16,4], none⟩,
     ⟨[16,18,18,7,12,9], none⟩,
     ⟨[7,16,18,16,10,3], some 0⟩,
     ⟨[15,13,18,14,1,7], some 0⟩,
     ⟨[6,10,13,14,6,8,7], none⟩,
     ⟨[13,1,8,9,13,16,14], none⟩,
     ⟨[4,5,9,18,3,11,12], some 10⟩,
     ⟨[8,11,9,16,8,3,6], some 2⟩,
     ⟨[17,3,0,13,17,6,12], some 4⟩,
     ⟨[8,11,3,4,12,14,9,7], none⟩,
     ⟨[17,2,7,9,5,9,9,15], none⟩,
     ⟨[8,10,9,16,14,15,9,5], some 12⟩,
     ⟨[17,1,0,14,10,11,9,12], some 4⟩,
     ⟨[8,9,1,5,6,3,2,3,7], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair11_17 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 11 17 := by
  intro h
  exact pair11_17_ordered B raw rb pass ((h _).symm)

theorem pair11_18_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8,12,8,11,8,4,6,13,1,8,8]) 11) 18 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8,12,8,11,8,4,6,13,1,8,8]) 18) 11 :=
  distinguish B raw rb pass [8,12,8,11,8,4,6,13,1,8,8] 11 18 ⟨[], none⟩
    [⟨[17,4,18,2,17,8,13,6,3,16,17,17,4], none⟩,
     ⟨[8,12,13,11,10,16,12,10,9,10,15,16,12], some 8⟩,
     ⟨[17,5,8,4,2,14,6,2,0,2,12,14,5], some 18⟩,
     ⟨[8,13,13,12,6,7,11,8,2,2,5,8,10,14], none⟩,
     ⟨[17,7,8,5,13,15,2,17,4,4,10,17,1,10], none⟩,
     ⟨[8,15,15,13,9,10,8,10,12,8,5,9,9,2], some 2⟩,
     ⟨[17,11,12,8,0,1,18,1,5,17,10,18,18,4], some 4⟩,
     ⟨[8,10,5,11,8,1,10,10,6,13,9,10,18,13,8], none⟩,
     ⟨[17,0,12,2,17,3,1,1,14,7,0,2,18,7,17], none⟩,
     ⟨[8,8,3,5,10,11,4,2,6,12,7,2,11,16,15], some 16⟩,
     ⟨[16,16,6,11,1,3,9,4,13,4,15,5,3,14,12], some 14⟩,
     ⟨[7,14,13,8,3,4,12,13,8,8,10,11,8,8,8,8], none⟩,
     ⟨[15,9,7,17,6,9,5,7,17,17,1,3,17,16,16,16], none⟩,
     ⟨[6,5,17,15,14,15,14,12,15,16,9,4,11,15,14,14], some 14⟩,
     ⟨[12,11,15,12,10,12,10,6,12,13,9,10,3,12,10,10], some 10⟩,
     ⟨[3,5,8,9,4,4,4,7,9,7,4,1,4,6,4,2,2], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair11_18 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 11 18 := by
  intro h
  exact pair11_18_ordered B raw rb pass (h _)

theorem pair12_13_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6,5]) 13) 12 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6,5]) 12) 13 :=
  distinguish B raw rb pass [6,5] 13 12 ⟨[10,4,7,4,1], none⟩
    [⟨[12,11,5,8,1,9,14,8,2], none⟩,
     ⟨[3,5,7,13,9,11,4,13,10], some 4⟩,
     ⟨[6,10,15,7,0,3,10,7,1], some 10⟩,
     ⟨[13,1,11,15,0,7,0,15,3], some 0⟩,
     ⟨[4,5,3,8,6,7,7,6,9,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair12_13 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 12 13 := by
  intro h
  exact pair12_13_ordered B raw rb pass ((h _).symm)

theorem pair14_16_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [7]) 16) 14 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [7]) 14) 16 :=
  distinguish B raw rb pass [7] 16 14 ⟨[6,1], none⟩
    [⟨[15,9,13,13,2], none⟩,
     ⟨[6,6,4,8,6], some 4⟩] (by decide +kernel) (by decide +kernel)

theorem pair14_16 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 14 16 := by
  intro h
  exact pair14_16_ordered B raw rb pass ((h _).symm)

end Fusion196.AdjacentSwaps
