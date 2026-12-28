import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Core

/-! Concrete arithmetic paths for the adjacent swap obstructions. -/
namespace Fusion196.AdjacentSwaps
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem pair02_03_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [2,15]) 3) 2 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [2,15]) 2) 3 :=
  distinguish B raw rb pass [2,15] 3 2 ⟨[], none⟩
    [⟨[5,10,5,6], none⟩,
     ⟨[11,0,11,12], none⟩,
     ⟨[2,2,2,5], some 6⟩] (by decide +kernel) (by decide +kernel)

theorem pair02_03 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 2 3 := by
  intro h
  exact pair02_03_ordered B raw rb pass ((h _).symm)

theorem pair02_06_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8,8]) 2) 6 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8,8]) 6) 2 :=
  distinguish B raw rb pass [8,8] 2 6 ⟨[13,9,0,13], none⟩
    [⟨[16,16,12,5,6,9,2,7], none⟩,
     ⟨[7,14,10,8,11,15,11,9], some 14⟩,
     ⟨[15,9,1,18,3,12,4,0], some 10⟩,
     ⟨[6,5,11,10,12,6,7,4,1], none⟩,
     ⟨[12,11,3,2,5,13,14,8,2], none⟩,
     ⟨[3,5,5,5,7,9,9,13,10], some 4⟩,
     ⟨[6,10,10,10,15,9,9,7,1], some 10⟩,
     ⟨[13,1,2,2,11,9,9,15,3], some 0⟩,
     ⟨[4,5,3,4,4,2,0,6,9,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair02_06 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 2 6 := by
  intro h
  exact pair02_06_ordered B raw rb pass (h _)

theorem pair02_08_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8]) 8) 2 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8]) 2) 8 :=
  distinguish B raw rb pass [8] 8 2 ⟨[6,13,9,0,13], none⟩
    [⟨[16,4,16,13,6,9,2,7], none⟩,
     ⟨[7,11,11,11,10,15,11,9], some 14⟩,
     ⟨[15,3,4,4,2,12,4,0], some 10⟩,
     ⟨[6,9,7,8,6,5,7,4,1], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair02_08 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 2 8 := by
  intro h
  exact pair02_08_ordered B raw rb pass ((h _).symm)

theorem pair02_12_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [17,5,8,4,2,14,6,2,0]) 2) 12 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [17,5,8,4,2,14,6,2,0]) 12) 2 :=
  distinguish B raw rb pass [17,5,8,4,2,14,6,2,0] 2 12 ⟨[4,6], some 18⟩
    [⟨[8,13,13,12,6,7,11,8,2,3,5,6,10,15], none⟩,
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

theorem pair02_12 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 2 12 := by
  intro h
  exact pair02_12_ordered B raw rb pass (h _)

theorem pair02_15_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 2) 15 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 15) 2 :=
  distinguish B raw rb pass [] 2 15 ⟨[3,2], none⟩
    [⟨[6,8,5,5], some 4⟩] (by decide +kernel) (by decide +kernel)

theorem pair02_15 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 2 15 := by
  intro h
  exact pair02_15_ordered B raw rb pass (h _)

theorem pair03_09_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 9) 3 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 3) 9 :=
  distinguish B raw rb pass [] 9 3 ⟨[], some 10⟩
    [⟨[7,9], some 0⟩] (by decide +kernel) (by decide +kernel)

theorem pair03_09 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 3 9 := by
  intro h
  exact pair03_09_ordered B raw rb pass ((h _).symm)

end Fusion196.AdjacentSwaps
