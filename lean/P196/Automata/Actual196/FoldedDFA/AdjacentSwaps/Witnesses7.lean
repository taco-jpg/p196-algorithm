import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Core

/-! Concrete arithmetic paths for the adjacent swap obstructions. -/
namespace Fusion196.AdjacentSwaps
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem pair16_17_ordered {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [7,16]) 17) 16 ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start [7,16]) 16) 17 :=
  distinguish B raw rb pass [7,16] 17 16 ⟨[13,9,4,6,8,9,7,2,3,5,5,8,14,14], some 14⟩
    [⟨[15,13,14,16,7,9,9,12,16,18,14,4,6,10,10,17,9,10], some 10⟩,
     ⟨[6,10,9,12,14,17,9,2,10,16,14,9,10,7,2,9,8,1,2], none⟩,
     ⟨[13,1,0,6,10,15,9,6,1,14,10,0,1,15,4,18,16,2,4], none⟩,
     ⟨[4,5,1,6,7,7,5,16,7,6,6,1,1,7,10,13,16,9,6], some 8⟩,
     ⟨[8,10,2,12,14,14,11,12,15,12,12,2,2,15,1,8,13,9,13], some 16⟩,
     ⟨[17,0,6,5,10,10,4,6,12,6,5,5,5,10,3,17,7,0,8], some 14⟩,
     ⟨[8,8,6,11,6,2,5,10,9,9,11,10,10,6,4,11,15,7,8,13], none⟩,
     ⟨[16,16,13,2,13,4,11,1,0,0,4,2,1,13,9,3,11,15,17,7], none⟩,
     ⟨[7,14,11,6,6,8,6,3,1,0,4,6,3,5,3,13,5,8,14,15], some 14⟩,
     ⟨[15,9,3,13,12,16,12,6,2,0,8,12,6,10,7,6,11,17,9,12], some 10⟩,
     ⟨[6,5,13,7,7,10,10,9,8,2,8,11,9,7,8,13,8,10,8,3,4], none⟩,
     ⟨[12,11,6,15,15,1,1,9,17,4,17,2,9,15,17,6,18,0,17,6,8], none⟩,
     ⟨[3,5,8,12,12,7,2,11,7,12,12,10,12,5,14,14,15,9,8,14,14], some 16⟩,
     ⟨[6,10,17,5,5,15,5,2,16,5,6,2,5,12,9,10,11,9,18,9,10], some 14⟩,
     ⟨[13,1,15,11,11,10,11,5,12,11,12,4,11,5,0,2,4,0,18,0,2], some 10⟩,
     ⟨[4,5,7,8,4,3,3,7,8,5,5,7,6,7,5,2,6,4,9,9,2,3], none⟩] (by decide +kernel) (by decide +kernel)

theorem pair16_17 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA 16 17 := by
  intro h
  exact pair16_17_ordered B raw rb pass ((h _).symm)

end Fusion196.AdjacentSwaps
