import P196.Automata.Actual196.FoldedDFA.TransitionImages.Core

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def input6 : List P := [[2,2], [2,2,6], [4,4,1,3], [4,4,1,3,6,9,10], [4], [6,10,4,4], [7,16,14]]
def rows6 : List (List Trace) := [
  [
    (⟨[2,2,6,14], some 16⟩, [.l ⟨[14], some 16⟩, .f ⟨[4,4,12,13,9], some 14⟩, .f ⟨[8,9,5,8,0], some 10⟩, .f ⟨[16,18,10,16,1], some 0⟩, .f ⟨[7,16,10,8,8,1], none⟩, .f ⟨[15,13,1,17,16,2], none⟩, .f ⟨[6,10,5,9,15,9], some 4⟩, .f ⟨[13,0,12,9,10,9], some 10⟩, .f ⟨[4,4,3,3,1,1,1], none⟩]),
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.r ⟨[9,10,6], none⟩, .f ⟨[4,4,13,9,0,13], none⟩, .f ⟨[8,9,6,9,2,7], none⟩]),
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.r ⟨[], none⟩]),
    (⟨[2,2,6,14], some 16⟩, [.l ⟨[14], some 16⟩, .f ⟨[8,13,9], some 14⟩, .f ⟨[17,7,0], some 10⟩, .f ⟨[8,15,7,1], none⟩, .f ⟨[17,10,15,2], none⟩, .f ⟨[8,9,7,8], some 4⟩]),
    (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[], some 4⟩]),
    (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩])],
  [
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.r ⟨[9,10,6], none⟩, .f ⟨[4,4,12,13,9,0,13], none⟩, .f ⟨[8,9,5,7,9,2,7], none⟩]),
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.r ⟨[], none⟩]),
    (⟨[4,6,12,4,8,9,6,6,9,3], none⟩, [.r ⟨[12,4,8,9,6,6,9,3], none⟩, .f ⟨[4,4,12,13,4,9,16,18,12,12,18,6], none⟩, .f ⟨[8,9,5,7,10,9,13,18,6,6,17,13], none⟩, .f ⟨[16,18,10,15,1,0,8,17,13,13,15,8], none⟩, .f ⟨[7,16,10,7,7,1,8,16,12,8,10,14], some 16⟩, .f ⟨[15,13,1,15,14,2,17,13,5,18,1,10], some 14⟩, .f ⟨[6,10,5,7,11,7,10,12,9,14,10,2,6], none⟩, .f ⟨[13,0,11,15,2,16,1,6,0,10,1,5,12], none⟩, .f ⟨[4,4,2,8,8,9,8,7,6,1,2,6,8], some 6⟩]),
    (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[], some 4⟩]),
    (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩])],
  [
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.r ⟨[], none⟩]),
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.l ⟨[9,10,6], none⟩, .f ⟨[8,13,9,0,13], none⟩, .f ⟨[17,6,9,2,7], none⟩, .f ⟨[8,14,15,11,9], some 14⟩, .f ⟨[17,9,12,4,0], some 10⟩, .f ⟨[8,8,3,7,4,1], none⟩]),
    (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[], some 4⟩]),
    (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩])],
  [
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.l ⟨[], none⟩]),
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.l ⟨[], none⟩, .f ⟨[13,0,9,8,12], none⟩, .f ⟨[4,4,9,17,11], some 6⟩, .f ⟨[8,9,9,15,3], some 14⟩, .f ⟨[17,9,9,10,8], some 8⟩, .f ⟨[8,8,0,1,9,16], none⟩, .f ⟨[16,16,0,3,9,13], none⟩, .f ⟨[7,14,7,3,13,3], some 8⟩, .f ⟨[15,8,15,7,6,7], some 16⟩, .f ⟨[6,14,14,13,13,13,14], none⟩, .f ⟨[13,9,10,8,8,8,10], none⟩, .f ⟨[4,4,1,9,16,16,9], some 2⟩, .f ⟨[8,8,3,9,13,13,9], some 6⟩, .f ⟨[16,16,7,9,7,7,9], some 14⟩, .f ⟨[7,14,14,16,16,14,17,4], none⟩, .f ⟨[15,9,10,14,14,10,15,9], none⟩, .f ⟨[6,6,1,6,10,6,7,6], some 0⟩, .f ⟨[12,12,2,13,0,13,14,12], some 0⟩, .f ⟨[3,6,5,6,4,4,9,8,3], none⟩]),
    (⟨[4,4,1,3,6,9,10,6], none⟩, [.l ⟨[], none⟩, .f ⟨[15,13,9,13], none⟩, .f ⟨[6,10,4,4], some 8⟩, .f ⟨[13,0,9,8], some 16⟩, .f ⟨[4,4,9,17,15], none⟩, .f ⟨[8,9,9,15,12], none⟩, .f ⟨[17,9,9,11,6], none⟩, .f ⟨[8,8,0,2,8], some 12⟩, .f ⟨[16,16,0,4,17], some 4⟩, .f ⟨[7,14,7,4,12,12], none⟩, .f ⟨[15,8,15,9,5,6], none⟩, .f ⟨[6,14,14,5,15,11], some 12⟩, .f ⟨[13,9,9,12,11,4], some 6⟩, .f ⟨[4,4,0,3,5,6,10], none⟩, .f ⟨[8,8,0,6,10,13,1], none⟩, .f ⟨[16,16,0,13,1,7,3], none⟩, .f ⟨[7,14,7,4,5,8,10], some 6⟩, .f ⟨[15,8,15,8,10,17,0], some 14⟩, .f ⟨[6,14,14,14,9,9,8,5], none⟩, .f ⟨[13,9,10,9,9,9,17,10], none⟩, .f ⟨[4,4,1,1,0,0,8,9], some 2⟩])],
  [
    (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[], some 4⟩]),
    (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩])],
  [
    (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[15,13,9,13], some 8⟩, .f ⟨[6,10,4,4,12], none⟩, .f ⟨[13,0,9,9,5], none⟩, .f ⟨[4,4,9,18,14], some 10⟩, .f ⟨[8,9,9,17,10], some 2⟩, .f ⟨[17,9,9,15,1], some 6⟩, .f ⟨[8,8,0,6,7,7], none⟩])],
  []]

theorem checked6 : checkClique (input6.map (fun p => p ++ [6])) rows6 = true := by
  decide +kernel

theorem image6 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA 6 7 :=
  checked_image B raw rb pass 6 input6 rows6 checked6

end Fusion196.TransitionImages
