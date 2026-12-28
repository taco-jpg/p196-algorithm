import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Core

/-! Concrete arithmetic paths for the adjacent swap obstructions. -/
namespace Fusion196.AdjacentSwaps
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem pair00_07_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8,9]) 7) 0 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [8,9]) 0) 7 :=
  distinguish B raw rb pass [8,9] 7 0 ⟨[], some 10⟩
    [⟨[16,18,0,15], some 0⟩,
     ⟨[7,16,9,6,6], none⟩,
     ⟨[15,12,9,13,12], none⟩,
     ⟨[6,9,3,4,7], some 6⟩] (by decide +kernel) (by decide +kernel)

theorem pair00_07 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 0 7 := by
  intro h
  exact pair00_07_ordered B raw rb pass ((h _).symm)

theorem pair00_15_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [11]) 0) 15 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [11]) 15) 0 :=
  distinguish B raw rb pass [11] 0 15 ⟨[8], none⟩
    [⟨[2,8,6,8], some 16⟩,
     ⟨[4,16,12,17], some 12⟩,
     ⟨[9,13,6,16], some 6⟩,
     ⟨[10,3,10,13,13], none⟩,
     ⟨[1,4,4,5,8], some 8⟩] (by decide +kernel) (by decide +kernel)

theorem pair00_15 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 0 15 := by
  intro h
  exact pair00_15_ordered B raw rb pass (h _)

theorem pair01_03_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [4,4]) 1) 3 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [4,4]) 3) 1 :=
  distinguish B raw rb pass [4,4] 1 3 ⟨[6,9,10,6], none⟩
    [⟨[8,8,6,2,13,9,0,13], none⟩,
     ⟨[16,16,12,5,6,9,2,7], none⟩,
     ⟨[7,14,10,8,11,15,11,9], some 14⟩,
     ⟨[15,9,1,18,3,12,4,0], some 10⟩,
     ⟨[6,5,11,10,12,6,7,4,1], none⟩,
     ⟨[12,11,3,2,5,13,14,8,2], none⟩,
     ⟨[3,5,5,5,7,9,9,13,10], some 4⟩,
     ⟨[6,10,10,10,15,9,9,7,1], some 10⟩,
     ⟨[13,1,2,2,11,9,9,15,3], some 0⟩,
     ⟨[4,5,3,4,4,2,0,6,9,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair01_03 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 1 3 := by
  intro h
  exact pair01_03_ordered B raw rb pass (h _)

theorem pair01_04_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [4]) 4) 1 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [4]) 1) 4 :=
  distinguish B raw rb pass [4] 4 1 ⟨[3,6,9,10,6], none⟩
    [⟨[8,2,8,6,13,9,0,13], none⟩,
     ⟨[16,4,16,13,6,9,2,7], none⟩,
     ⟨[7,11,11,11,10,15,11,9], some 14⟩,
     ⟨[15,3,4,4,2,12,4,0], some 10⟩,
     ⟨[6,9,7,8,6,5,7,4,1], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair01_04 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 1 4 := by
  intro h
  exact pair01_04_ordered B raw rb pass ((h _).symm)

theorem pair01_07_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 1) 7 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 7) 1 :=
  distinguish B raw rb pass [] 1 7 ⟨[11,10], none⟩
    [⟨[14,3,3,2], none⟩,
     ⟨[5,8,6,5], some 4⟩] (by decide +kernel) (by decide +kernel)

theorem pair01_07 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 1 7 := by
  intro h
  exact pair01_07_ordered B raw rb pass (h _)

theorem pair01_14_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [16,18]) 14) 1 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [16,18]) 1) 14 :=
  distinguish B raw rb pass [16,18] 14 1 ⟨[], some 0⟩
    [⟨[7,16,10,6,5], none⟩,
     ⟨[15,13,1,13,10], none⟩,
     ⟨[6,10,5,5,5], some 2⟩,
     ⟨[13,0,11,10,10], some 4⟩,
     ⟨[4,4,2,3,2,5], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair01_14 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 1 14 := by
  intro h
  exact pair01_14_ordered B raw rb pass ((h _).symm)

end Fusion196.AdjacentSwaps
