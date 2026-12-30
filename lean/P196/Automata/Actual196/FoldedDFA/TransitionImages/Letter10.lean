import P196.Automata.Actual196.FoldedDFA.TransitionImages.Core

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def input10 : List P := [[1,7,11], [4,4,1,3,6,9], [5], [6], [6,10], []]
def rows10 : List (List Trace) := [
  [
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.r ⟨[6], none⟩, .f ⟨[2,15,3,1,13], none⟩, .f ⟨[5,10,7,3,7], none⟩, .f ⟨[11,0,15,6,14], none⟩, .f ⟨[2,2,6,12,11], some 10⟩, .f ⟨[4,4,13,5,4], some 2⟩, .f ⟨[8,9,6,11,8], some 4⟩, .f ⟨[16,18,13,2,17], some 8⟩, .f ⟨[7,16,13,6,10,16], none⟩, .f ⟨[15,13,7,14,1,14], none⟩, .f ⟨[6,10,11,12,6,6], some 10⟩, .f ⟨[13,1,4,5,13,13], some 0⟩, .f ⟨[4,5,5,9,9,8,4], none⟩]),
    (⟨[1,7,11,10], none⟩, [.l ⟨[], none⟩, .f ⟨[11,1], none⟩, .f ⟨[2,3], some 2⟩]),
    (⟨[1,7,11,10], none⟩, [.l ⟨[], none⟩, .f ⟨[13,1], none⟩, .f ⟨[4,5], some 2⟩]),
    (⟨[1,7,11,10], none⟩, [.l ⟨[], none⟩, .f ⟨[13,1,2], none⟩, .f ⟨[4,5,3], some 4⟩]),
    (⟨[1,7,11,10], none⟩, [.l ⟨[], none⟩, .f ⟨[1], some 2⟩])],
  [
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.l ⟨[6], none⟩, .f ⟨[11,0,13], none⟩, .f ⟨[2,2,4], some 8⟩]),
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.l ⟨[6], none⟩, .f ⟨[13,0,13], none⟩, .f ⟨[4,4,4], some 8⟩]),
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.l ⟨[6], none⟩, .f ⟨[13,1,1,13], none⟩, .f ⟨[4,5,2,5], some 8⟩]),
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.l ⟨[6], none⟩, .f ⟨[1,7], some 12⟩, .f ⟨[2,15], some 4⟩, .f ⟨[5,10], some 10⟩, .f ⟨[11,1], some 2⟩, .f ⟨[2,3,3], none⟩])],
  [
    (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩, .f ⟨[13,0,15,8], none⟩, .f ⟨[4,4,6,14], some 16⟩, .f ⟨[8,8,13,9], some 14⟩, .f ⟨[16,17,7,0], some 10⟩, .f ⟨[7,15,15,7,1], none⟩, .f ⟨[15,11,11,15,2], none⟩, .f ⟨[6,8,4,8,8], some 4⟩]),
    (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩, .f ⟨[13,1,1,15,8], none⟩, .f ⟨[4,5,2,7,14], some 16⟩, .f ⟨[8,10,4,15,9], some 14⟩, .f ⟨[17,0,10,11,0], some 10⟩, .f ⟨[8,8,1,3,2,1], none⟩]),
    (⟨[10,6,14], some 14⟩, [.r ⟨[6,14], some 14⟩, .f ⟨[11,0,14,9], some 10⟩, .f ⟨[2,2,5,5,1], none⟩])],
  [
    (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[4,4,6], some 4⟩, .f ⟨[13,1,1,9,8,12], some 8⟩, .f ⟨[4,5,2,10,17,11,11], none⟩, .f ⟨[8,10,5,1,16,4,4], none⟩, .f ⟨[17,0,11,3,12,9,8], none⟩, .f ⟨[8,8,2,5,6,2,18], some 16⟩, .f ⟨[16,16,4,10,12,5,17], some 14⟩, .f ⟨[7,14,11,5,4,8,13,13], none⟩, .f ⟨[15,9,3,11,8,17,7,8], none⟩, .f ⟨[6,5,13,5,10,16,15,15], some 16⟩, .f ⟨[12,11,6,12,1,14,12,12], some 14⟩, .f ⟨[3,5,8,9,4,6,8,6,8], none⟩]),
    (⟨[10,6,14], some 14⟩, [.r ⟨[6,14], some 14⟩, .f ⟨[13,0,14,9], some 10⟩, .f ⟨[4,4,5,5,1], none⟩])],
  [
    (⟨[10,6,14], some 14⟩, [.r ⟨[6,14], some 14⟩, .f ⟨[13,1,1,14,9], some 10⟩, .f ⟨[4,5,2,6,5,1], none⟩])],
  []]

theorem checked10 : checkClique (input10.map (fun p => p ++ [10])) rows10 = true := by
  decide +kernel

theorem image10 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA 10 6 :=
  checked_image B raw rb pass 10 input10 rows10 checked10

end Fusion196.TransitionImages
