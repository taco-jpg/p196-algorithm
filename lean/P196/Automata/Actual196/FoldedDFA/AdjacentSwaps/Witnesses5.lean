import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Core

/-! Concrete arithmetic paths for the adjacent swap obstructions. -/
namespace Fusion196.AdjacentSwaps
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem pair07_18_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 18) 7 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start []) 7) 18 :=
  distinguish B raw rb pass [] 18 7 ⟨[], some 0⟩
    [⟨[15,16], some 2⟩,
     ⟨[6,13,9], none⟩,
     ⟨[13,7,0], none⟩,
     ⟨[4,11,7], some 0⟩,
     ⟨[9,2,15], some 0⟩,
     ⟨[18,5,10], some 2⟩,
     ⟨[9,14,6,3], none⟩,
     ⟨[10,4,11,9], some 6⟩,
     ⟨[1,5,6,1,16], none⟩,
     ⟨[2,10,12,3,13], none⟩,
     ⟨[5,1,5,8,7], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair07_18 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 7 18 := by
  intro h
  exact pair07_18_ordered B raw rb pass ((h _).symm)

theorem pair08_09_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [17,9,9,10]) 9) 8 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [17,9,9,10]) 8) 9 :=
  distinguish B raw rb pass [17,9,9,10] 9 8 ⟨[], none⟩
    [⟨[8,8,0,1,9,17], some 18⟩,
     ⟨[16,16,0,3,9,15], some 18⟩,
     ⟨[7,14,7,3,13,5,15], none⟩,
     ⟨[15,8,15,7,6,12,11], none⟩,
     ⟨[6,14,14,13,13,9,5], some 4⟩,
     ⟨[13,9,10,8,7,9,11], some 8⟩,
     ⟨[4,4,1,9,15,17,1,10], none⟩,
     ⟨[8,8,3,9,11,15,4,1], none⟩,
     ⟨[16,16,7,9,3,11,9,2], none⟩,
     ⟨[7,14,14,16,12,5,1,12], some 4⟩,
     ⟨[15,9,10,14,5,11,3,4], some 10⟩,
     ⟨[6,6,1,6,10,7,5,7,5], none⟩,
     ⟨[12,12,2,13,0,15,10,14,10], none⟩,
     ⟨[3,6,5,6,4,6,7,6,6], some 2⟩] (by decide +kernel) (by decide +kernel)

theorem pair08_09 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 8 9 := by
  intro h
  exact pair08_09_ordered B raw rb pass ((h _).symm)

theorem pair08_12_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [13,0,9]) 8) 12 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [13,0,9]) 12) 8 :=
  distinguish B raw rb pass [13,0,9] 8 12 ⟨[], some 8⟩
    [⟨[4,4,10,2,11,16], none⟩,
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

theorem pair08_12 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 8 12 := by
  intro h
  exact pair08_12_ordered B raw rb pass (h _)

theorem pair09_13_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [4,4]) 13) 9 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [4,4]) 9) 13 :=
  distinguish B raw rb pass [4,4] 13 9 ⟨[], some 14⟩
    [⟨[8,9,9,7], some 10⟩,
     ⟨[16,18,18,15], some 0⟩,
     ⟨[7,16,18,15,6], none⟩,
     ⟨[15,13,18,11,13], none⟩,
     ⟨[6,10,13,11,6], some 8⟩,
     ⟨[13,1,8,3,13], some 16⟩,
     ⟨[4,5,9,11,7,11], none⟩,
     ⟨[8,11,9,2,16,3], none⟩,
     ⟨[17,2,9,6,12,7], none⟩,
     ⟨[8,10,11,15,9,10], some 14⟩,
     ⟨[17,1,4,12,0,2], some 10⟩,
     ⟨[8,9,5,7,3,2,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair09_13 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 9 13 := by
  intro h
  exact pair09_13_ordered B raw rb pass ((h _).symm)

theorem pair09_14_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [13,2]) 9) 14 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [13,2]) 14) 9 :=
  distinguish B raw rb pass [13,2] 9 14 ⟨[12,6,0,15,3], some 0⟩
    [⟨[4,6,7,5,3,9,6,6,9,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair09_14 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 9 14 := by
  intro h
  exact pair09_14_ordered B raw rb pass (h _)

theorem pair10_11_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [13,1,4,1,16,5,8]) 10) 11 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [13,1,4,1,16,5,8]) 11) 10 :=
  distinguish B raw rb pass [13,1,4,1,16,5,8] 10 11 ⟨[13,17,2,9,15,17,6,18,0,17,6,8], none⟩
    [⟨[4,5,5,5,8,12,13,10,3,5,12,10,12,5,14,14,15,9,8,14,14], some 16⟩,
     ⟨[8,10,10,10,17,5,8,1,7,11,5,2,5,12,9,10,11,9,18,9,10], some 14⟩,
     ⟨[17,1,2,2,15,11,16,2,15,2,11,4,11,5,0,2,4,0,18,0,2], some 10⟩,
     ⟨[8,9,3,4,8,8,9,9,8,8,4,6,6,7,5,2,6,4,9,9,2,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair10_11 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 10 11 := by
  intro h
  exact pair10_11_ordered B raw rb pass (h _)

end Fusion196.AdjacentSwaps
