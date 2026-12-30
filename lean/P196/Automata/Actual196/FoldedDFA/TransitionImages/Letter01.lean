import P196.Automata.Actual196.FoldedDFA.TransitionImages.Core

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def input1 : List P := [[], [4,4], [7,16,14,6], [8,8,0], [10,6], [16,16,0,2], [16,18,14]]
def rows1 : List (List Trace) := [
  [
    (⟨[1,7,11,10], none⟩, [.l ⟨[7,11,10], none⟩, .f ⟨[8,8,2,15,3,2], none⟩, .f ⟨[16,16,5,10,7,4], none⟩, .f ⟨[7,14,12,6,8,11], some 8⟩, .f ⟨[15,9,5,13,17,2], some 18⟩, .f ⟨[6,5,15,9,12,10,11], none⟩, .f ⟨[12,11,11,0,6,2,4], none⟩, .f ⟨[3,5,4,2,6,8,6], some 8⟩]),
    (⟨[7,16,14,6,1], none⟩, [.r ⟨[], none⟩]),
    (⟨[1,7,11,10], none⟩, [.l ⟨[7,11,10], none⟩, .f ⟨[16,16,0,2,15,3,2], none⟩, .f ⟨[7,14,7,2,8,9,5], some 4⟩, .f ⟨[15,8,15,4,16,18,10], some 8⟩, .f ⟨[6,14,14,10,11,16,10,9], none⟩, .f ⟨[13,9,10,2,4,14,2,0], none⟩, .f ⟨[4,4,1,3,6,9,7,2], some 0⟩]),
    (⟨[1,7,11,10], none⟩, [.l ⟨[7,11,10], none⟩, .f ⟨[1,7,7,8,9,3], some 2⟩]),
    (⟨[16,16,0,2,1,17], some 14⟩, [.r ⟨[17], some 14⟩, .f ⟨[3,15], some 10⟩, .f ⟨[7,11], some 2⟩, .f ⟨[15,2], some 6⟩, .f ⟨[6,8,8], none⟩]),
    (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩])],
  [
    (⟨[7,16,14,6,1], none⟩, [.r ⟨[], none⟩]),
    (⟨[8,8,0,1,0,18], some 16⟩, [.r ⟨[0,18], some 16⟩, .f ⟨[8,8,2,1,17], some 14⟩, .f ⟨[16,16,4,3,15], some 10⟩, .f ⟨[7,14,11,7,9,7], none⟩, .f ⟨[15,9,3,15,18,14], none⟩, .f ⟨[6,5,13,9,15,14], some 10⟩, .f ⟨[12,11,7,0,12,10], some 2⟩, .f ⟨[3,5,9,7,3,4,3], none⟩]),
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.l ⟨[3,6,9,10,6], none⟩, .f ⟨[1,7,7,4,9,16,0,7], some 12⟩, .f ⟨[2,14,14,9,9,12,1,15], some 4⟩, .f ⟨[5,9,10,0,0,5,4,10], some 10⟩, .f ⟨[11,9,0,1,0,10,9,1], some 2⟩, .f ⟨[2,1,10,1,1,1,0,11,3], none⟩, .f ⟨[4,3,0,3,2,2,1,2,7], none⟩]),
    (⟨[16,16,0,2,1,17], some 14⟩, [.r ⟨[17], some 14⟩, .f ⟨[8,8,3,15], some 10⟩, .f ⟨[16,16,7,11], some 2⟩, .f ⟨[7,14,14,9,4], none⟩, .f ⟨[15,9,9,9,9], none⟩, .f ⟨[6,6,0,0,0], some 0⟩]),
    (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩])],
  [
    (⟨[7,16,14,6,1], none⟩, [.l ⟨[], none⟩]),
    (⟨[7,16,14,6,1], none⟩, [.l ⟨[], none⟩, .f ⟨[1,7,7], some 2⟩]),
    (⟨[7,16,14,6,1], none⟩, [.l ⟨[], none⟩, .f ⟨[7,14,7,2,3], some 2⟩, .f ⟨[15,8,15,4,6], some 4⟩, .f ⟨[6,14,14,10,10,10], none⟩, .f ⟨[13,9,10,2,2,2], none⟩, .f ⟨[4,4,1,3,4,4], some 4⟩]),
    (⟨[7,16,14,6,1], none⟩, [.l ⟨[], none⟩, .f ⟨[7,16,14,6], some 2⟩, .f ⟨[15,13,9,13], some 4⟩, .f ⟨[6,10,4,4,8], none⟩, .f ⟨[13,0,9,8,16], none⟩, .f ⟨[4,4,9,17,15], some 14⟩, .f ⟨[8,9,9,15,12], some 10⟩, .f ⟨[17,9,9,11,6], some 2⟩, .f ⟨[8,8,0,2,8,8], none⟩])],
  [
    (⟨[8,8,0,1,0,18], some 16⟩, [.l ⟨[0,18], some 16⟩, .f ⟨[1,7,7,1,9,16], none⟩, .f ⟨[2,14,14,3,9,13], none⟩, .f ⟨[5,9,9,8,9,7], none⟩]),
    (⟨[16,16,0,2,1,17], some 14⟩, [.r ⟨[17], some 14⟩, .f ⟨[16,16,0,3,15], some 10⟩, .f ⟨[7,14,7,3,9,7], none⟩, .f ⟨[15,8,15,6,18,14], none⟩, .f ⟨[6,14,14,12,15,14], some 10⟩, .f ⟨[13,9,10,6,12,10], some 2⟩, .f ⟨[4,4,1,7,9,4,3], none⟩]),
    (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩])],
  [
    (⟨[16,16,0,2,1,17], some 14⟩, [.r ⟨[17], some 14⟩, .f ⟨[1,7,7,9,13], none⟩, .f ⟨[2,14,15,9,7], none⟩, .f ⟨[5,9,11,9,15], none⟩, .f ⟨[11,9,3,0,12], none⟩, .f ⟨[2,1,13,3,3], some 6⟩, .f ⟨[4,3,6,7,6], some 12⟩, .f ⟨[8,6,12,14,13], some 4⟩, .f ⟨[16,13,5,10,7], some 10⟩, .f ⟨[7,11,9,6,8,8], none⟩, .f ⟨[15,2,9,13,16,16], none⟩, .f ⟨[6,8,12,3,11,14], some 14⟩, .f ⟨[12,17,4,8,3,10], some 10⟩, .f ⟨[3,11,12,12,11,4,2], none⟩, .f ⟨[7,3,6,6,3,9,4], none⟩]),
    (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩, .f ⟨[1,7,7,1], none⟩])],
  [
    (⟨[16,16,0,2,1,17], some 14⟩, [.l ⟨[17], some 14⟩, .f ⟨[7,16,14,6,9,13], none⟩, .f ⟨[15,13,9,14,9,7], none⟩, .f ⟨[6,10,4,5,4,17], some 14⟩, .f ⟨[13,0,9,10,9,15], some 10⟩, .f ⟨[4,4,10,0,1,6,7], none⟩, .f ⟨[8,9,0,1,2,12,14], none⟩, .f ⟨[16,18,0,2,5,5,10], none⟩, .f ⟨[7,16,9,2,7,10,6], some 2⟩, .f ⟨[15,12,9,5,15,0,13], some 4⟩, .f ⟨[6,9,2,15,11,6,4,8], none⟩, .f ⟨[12,18,5,11,3,13,8,16], none⟩, .f ⟨[3,12,14,7,5,7,12,15], some 14⟩, .f ⟨[7,5,9,15,10,15,5,12], some 10⟩, .f ⟨[14,11,9,11,2,11,12,5], some 2⟩, .f ⟨[5,7,2,2,4,4,5,8,7], none⟩])],
  []]

theorem checked1 : checkClique (input1.map (fun p => p ++ [1])) rows1 = true := by
  decide +kernel

theorem image1 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA 1 7 :=
  checked_image B raw rb pass 1 input1 rows1 checked1

end Fusion196.TransitionImages
