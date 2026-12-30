import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Core

/-! Concrete arithmetic paths for the adjacent swap obstructions. -/
namespace Fusion196.AdjacentSwaps
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem pair03_15_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [2]) 15) 3 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [2]) 3) 15 :=
  distinguish B raw rb pass [2] 15 3 ⟨[2], none⟩
    [⟨[4,7,10,5], none⟩,
     ⟨[8,15,0,11], none⟩,
     ⟨[17,10,2,3], none⟩,
     ⟨[8,9,3,5], some 6⟩] (by decide +kernel) (by decide +kernel)

theorem pair03_15 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 3 15 := by
  intro h
  exact pair03_15_ordered B raw rb pass ((h _).symm)

theorem pair04_06_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6,10,4]) 4) 6 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6,10,4]) 6) 4 :=
  distinguish B raw rb pass [6,10,4] 4 6 ⟨[], some 4⟩
    [⟨[13,0,9,12,8], some 8⟩,
     ⟨[4,4,10,2,11,16], none⟩,
     ⟨[8,9,0,6,3,14], none⟩,
     ⟨[16,18,0,12,7,9], none⟩,
     ⟨[7,16,9,3,10,16], some 18⟩,
     ⟨[15,12,9,8,1,14], some 18⟩,
     ⟨[6,9,2,18,9,6,14], none⟩,
     ⟨[12,18,5,16,9,14,9], none⟩,
     ⟨[3,12,14,12,7,5,5], some 0⟩,
     ⟨[7,5,10,5,15,10,10], some 0⟩,
     ⟨[14,11,0,12,11,2,1], some 2⟩,
     ⟨[5,7,2,3,5,4,3,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair04_06 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 4 6 := by
  intro h
  exact pair04_06_ordered B raw rb pass (h _)

theorem pair04_07_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [5,10]) 7) 4 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [5,10]) 4) 7 :=
  distinguish B raw rb pass [5,10] 7 4 ⟨[], none⟩
    [⟨[11,0,9,14], none⟩,
     ⟨[2,2,10,4], some 10⟩,
     ⟨[4,5,0,10], some 0⟩,
     ⟨[8,10,1,0], some 2⟩,
     ⟨[17,0,3,0], some 4⟩,
     ⟨[8,8,3,3,4], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair04_07 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 4 7 := by
  intro h
  exact pair04_07_ordered B raw rb pass ((h _).symm)

theorem pair04_10_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6]) 10) 4 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [6]) 4) 10 :=
  distinguish B raw rb pass [6] 10 4 ⟨[4,6], some 4⟩
    [⟨[12,9,0,9,12], some 8⟩,
     ⟨[3,2,10,10,2,11], none⟩,
     ⟨[6,5,1,1,6,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair04_10 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 4 10 := by
  intro h
  exact pair04_10_ordered B raw rb pass ((h _).symm)

theorem pair04_11_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 4) 11 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 11) 4 :=
  distinguish B raw rb pass [] 4 11 ⟨[], some 14⟩
    [⟨[2,6,9], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair04_11 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 4 11 := by
  intro h
  exact pair04_11_ordered B raw rb pass (h _)

theorem pair04_14_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [13,9,10,2]) 4) 14 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [13,9,10,2]) 14) 4 :=
  distinguish B raw rb pass [13,9,10,2] 4 14 ⟨[14], some 10⟩
    [⟨[4,4,1,3,7,9,9,6], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair04_14 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 4 14 := by
  intro h
  exact pair04_14_ordered B raw rb pass (h _)

end Fusion196.AdjacentSwaps
