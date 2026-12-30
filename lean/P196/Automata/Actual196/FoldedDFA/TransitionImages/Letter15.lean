import P196.Automata.Actual196.FoldedDFA.TransitionImages.Core

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def input15 : List P := [[2], [4,4], [7,14,11,8,10], [11,0], []]
def rows15 : List (List Trace) := [
  [
    (⟨[2,15,3,2], none⟩, [.l ⟨[3,2], none⟩, .f ⟨[8,9,10,7,4], none⟩, .f ⟨[17,9,0,15,8], none⟩, .f ⟨[8,7,10,6,14], some 16⟩, .f ⟨[16,15,0,14,9], some 14⟩, .f ⟨[7,13,6,5,5,5], none⟩, .f ⟨[15,6,13,10,10,10], none⟩, .f ⟨[6,12,10,5,2,2], some 2⟩, .f ⟨[13,5,1,11,4,4], some 4⟩, .f ⟨[4,9,6,3,6,8,8], none⟩]),
    (⟨[7,14,11,8,10,15,11,9], some 14⟩, [.r ⟨[11,9], some 14⟩, .f ⟨[5,11,4,0], some 10⟩, .f ⟨[11,2,9,1], some 0⟩, .f ⟨[2,4,11,10,1], none⟩, .f ⟨[4,9,3,1,3], none⟩]),
    (⟨[2,15,3,2], none⟩, [.l ⟨[3,2], none⟩, .f ⟨[2,2,6,9,5], some 4⟩]),
    (⟨[2,15,3,2], none⟩, [.l ⟨[3,2], none⟩, .f ⟨[6,9,5], some 4⟩])],
  [
    (⟨[7,14,11,8,10,15,11,9], some 14⟩, [.r ⟨[11,9], some 14⟩, .f ⟨[8,9,11,4,0], some 10⟩, .f ⟨[17,9,2,9,1], some 0⟩, .f ⟨[8,7,12,11,10,1], none⟩, .f ⟨[16,15,5,4,1,3], none⟩, .f ⟨[7,13,11,9,5,4], some 6⟩, .f ⟨[15,7,3,9,11,8], some 12⟩, .f ⟨[6,13,10,13,1,10,11], none⟩, .f ⟨[13,7,2,7,4,1,4], none⟩, .f ⟨[4,11,9,9,11,5,5], some 8⟩, .f ⟨[9,3,0,0,3,11,10], some 16⟩, .f ⟨[18,6,0,0,7,3,2], some 14⟩, .f ⟨[9,15,6,0,7,10,5,7], none⟩, .f ⟨[10,5,12,6,7,8,6,12], some 14⟩, .f ⟨[1,6,8,9,13,15,14,9,8], none⟩, .f ⟨[2,12,17,9,7,12,9,9,17], none⟩, .f ⟨[5,5,15,9,16,5,0,0,16], none⟩, .f ⟨[10,11,11,0,13,11,0,1,13], none⟩, .f ⟨[1,3,4,2,4,6,2,1,5], some 8⟩]),
    (⟨[11,0,15,8], none⟩, [.r ⟨[8], none⟩, .f ⟨[8,9,10,17], none⟩, .f ⟨[17,9,1,16], none⟩, .f ⟨[8,7,11,8], some 14⟩, .f ⟨[16,15,2,18], some 8⟩, .f ⟨[7,13,8,11,17], none⟩, .f ⟨[15,6,18,3,16], none⟩, .f ⟨[6,12,15,12,10], some 14⟩, .f ⟨[13,5,12,6,2], some 10⟩, .f ⟨[4,9,8,9,8,3], none⟩]),
    (⟨[15], some 16⟩, [.r ⟨[], some 16⟩, .f ⟨[8,9,11], some 14⟩, .f ⟨[17,9,3], some 10⟩, .f ⟨[8,7,13,4], none⟩, .f ⟨[16,15,6,9], none⟩, .f ⟨[7,13,12,15], some 18⟩, .f ⟨[15,7,6,12], some 18⟩, .f ⟨[6,13,13,9,12], none⟩, .f ⟨[13,7,8,0,6], none⟩, .f ⟨[4,11,15,8,6], some 12⟩, .f ⟨[9,3,11,17,13], some 4⟩, .f ⟨[18,7,3,16,7], some 10⟩, .f ⟨[9,16,10,10,14,8], none⟩, .f ⟨[10,6,8,2,6,13], some 16⟩, .f ⟨[1,7,14,10,8,10,11], none⟩, .f ⟨[2,15,9,1,18,1,4], none⟩, .f ⟨[5,10,9,4,16,3,8], none⟩, .f ⟨[11,0,9,10,12,7,16], none⟩, .f ⟨[2,2,10,0,4,10,14], some 14⟩, .f ⟨[4,5,0,1,9,1,10], some 10⟩, .f ⟨[8,10,0,2,18,3,1], some 2⟩, .f ⟨[17,0,1,5,16,7,2], some 4⟩, .f ⟨[8,8,1,6,12,14,9,6], none⟩, .f ⟨[16,16,2,13,5,9,9,13], none⟩, .f ⟨[7,14,9,6,9,15,9,3], some 8⟩, .f ⟨[15,8,9,14,9,10,9,7], some 16⟩, .f ⟨[6,14,18,4,5,1,0,17,14], none⟩, .f ⟨[13,9,17,9,10,2,1,15,10], none⟩, .f ⟨[4,4,8,8,1,3,3,7,7], some 2⟩])],
  [
    (⟨[7,14,11,8,10,15,11,9], some 14⟩, [.l ⟨[11,9], some 14⟩, .f ⟨[2,2,6,8,2,5], none⟩]),
    (⟨[7,14,11,8,10,15,11,9], some 14⟩, [.l ⟨[11,9], some 14⟩, .f ⟨[6,8,2,5], none⟩])],
  [
    (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩, .f ⟨[6,14], some 16⟩, .f ⟨[13,9], some 14⟩, .f ⟨[4,4,5], none⟩])],
  []]

theorem checked15 : checkClique (input15.map (fun p => p ++ [15])) rows15 = true := by
  decide +kernel

theorem image15 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA 15 5 :=
  checked_image B raw rb pass 15 input15 rows15 checked15

end Fusion196.TransitionImages
