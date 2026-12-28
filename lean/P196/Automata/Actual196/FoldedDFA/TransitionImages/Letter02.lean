import P196.Automata.Actual196.FoldedDFA.TransitionImages.Core

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def input2 : List P := [[], [2], [2,2], [7,14,7], [13,9,10], [15,13,9,13], [16,16,4,13,6,9]]
def rows2 : List (List Trace) := [
  [
    (⟨[2,2,6,14], some 16⟩, [.r ⟨[6,14], some 16⟩, .f ⟨[4,13,9], some 14⟩, .f ⟨[9,7,0], some 10⟩, .f ⟨[18,14,1], some 0⟩, .f ⟨[9,14,6,1], none⟩, .f ⟨[10,4,11,7], some 2⟩, .f ⟨[1,5,6,9,9], none⟩]),
    (⟨[2,2,6,14], some 16⟩, [.l ⟨[2,6,14], some 16⟩, .f ⟨[4,4,4,4,13,9], some 14⟩, .f ⟨[8,8,8,9,7,0], some 10⟩, .f ⟨[16,16,16,18,14,1], some 0⟩, .f ⟨[7,14,14,16,14,6,1], none⟩, .f ⟨[15,9,10,14,9,13,2], none⟩, .f ⟨[6,6,1,6,5,4,6], some 4⟩]),
    (⟨[7,14,7,2,3,9,13], none⟩, [.r ⟨[3,9,13], none⟩, .f ⟨[4,7,9,7], none⟩]),
    (⟨[2,15,3,2], none⟩, [.l ⟨[15,3,2], none⟩, .f ⟨[4,4,1,3,8,9,5], some 4⟩]),
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[], none⟩]),
    (⟨[16,16,4,13,6,9,2,7], none⟩, [.r ⟨[7], none⟩])],
  [
    (⟨[2,2,6,14], some 16⟩, [.l ⟨[6,14], some 16⟩, .f ⟨[4,4,4,13,9], some 14⟩, .f ⟨[8,8,9,7,0], some 10⟩, .f ⟨[16,16,18,14,1], some 0⟩, .f ⟨[7,14,16,14,6,1], none⟩, .f ⟨[15,9,14,9,13,2], none⟩, .f ⟨[6,6,5,5,4,6], some 4⟩]),
    (⟨[7,14,7,2,3,9,13], none⟩, [.r ⟨[3,9,13], none⟩, .f ⟨[4,4,7,9,7], none⟩]),
    (⟨[13,9,10,2,4,14,14], some 10⟩, [.r ⟨[4,14,14], some 10⟩, .f ⟨[4,4,9,9,10], some 2⟩, .f ⟨[8,9,9,9,0], some 6⟩]),
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[], none⟩]),
    (⟨[16,16,4,13,6,9,2,7], none⟩, [.r ⟨[7], none⟩])],
  [
    (⟨[7,14,7,2,3,9,13], none⟩, [.r ⟨[3,9,13], none⟩, .f ⟨[4,4,4,7,9,7], none⟩]),
    (⟨[13,9,10,2,4,14,14], some 10⟩, [.r ⟨[4,14,14], some 10⟩, .f ⟨[4,4,4,9,9,10], some 2⟩, .f ⟨[8,8,9,9,9,0], some 6⟩]),
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[], none⟩]),
    (⟨[16,16,4,13,6,9,2,7], none⟩, [.r ⟨[7], none⟩])],
  [
    (⟨[13,9,10,2,4,14,14], some 10⟩, [.r ⟨[4,14,14], some 10⟩, .f ⟨[15,8,15,4,9,9,10], some 2⟩, .f ⟨[6,14,14,10,14,9,0,3], none⟩, .f ⟨[13,9,10,2,9,9,1,6], none⟩, .f ⟨[4,4,1,3,11,18,10,7], some 12⟩, .f ⟨[8,8,2,7,3,18,1,16], some 4⟩, .f ⟨[16,16,4,14,7,16,4,12], some 10⟩, .f ⟨[7,14,11,9,12,14,11,7,4], none⟩, .f ⟨[15,9,4,0,6,10,3,15,8], none⟩, .f ⟨[6,5,14,4,6,7,4,9,14], some 16⟩, .f ⟨[12,11,8,9,12,14,9,9,9], some 14⟩, .f ⟨[3,5,10,18,2,8,5,0,0,5], none⟩, .f ⟨[6,11,1,17,5,16,10,0,0,10], none⟩, .f ⟨[13,2,4,14,12,13,1,1,1,1], none⟩, .f ⟨[4,6,6,9,8,7,5,2,2,2], some 2⟩]),
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[], none⟩, .f ⟨[15,8,15,4], none⟩, .f ⟨[6,14,14,10], some 8⟩, .f ⟨[13,9,10,1], some 18⟩, .f ⟨[4,4,1,2,10], none⟩, .f ⟨[8,8,2,5,1], none⟩]),
    (⟨[16,16,4,13,6,9,2,7], none⟩, [.r ⟨[7], none⟩, .f ⟨[15,8,15,4,14], none⟩, .f ⟨[6,14,14,10,9], some 10⟩, .f ⟨[13,9,10,2,0], some 2⟩, .f ⟨[4,4,1,3,2,2], none⟩])],
  [
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[], none⟩, .f ⟨[4,4,1,3], some 4⟩]),
    (⟨[16,16,4,13,6,9,2,7], none⟩, [.r ⟨[7], none⟩, .f ⟨[4,4,1,3,9], some 14⟩, .f ⟨[8,8,2,7,9], some 8⟩])],
  [
    (⟨[16,16,4,13,6,9,2,7], none⟩, [.r ⟨[7], none⟩, .f ⟨[6,10,4,4,6,9], some 14⟩, .f ⟨[13,0,9,8,13,9], some 8⟩, .f ⟨[4,4,9,17,12,3,18], none⟩, .f ⟨[8,9,9,15,5,8,17], none⟩, .f ⟨[17,9,9,10,11,17,15], none⟩, .f ⟨[8,8,0,1,3,10,14], some 12⟩, .f ⟨[16,16,0,2,7,1,10], some 6⟩, .f ⟨[7,14,7,2,9,8,2,7], none⟩, .f ⟨[15,8,15,4,18,16,4,14], none⟩, .f ⟨[6,14,14,10,13,16,11,9], some 10⟩, .f ⟨[13,9,10,2,8,14,4,0], some 2⟩, .f ⟨[4,4,1,3,10,13,9,4,2], none⟩, .f ⟨[8,8,2,7,1,7,9,9,4], none⟩])],
  []]

theorem checked2 : checkClique (input2.map (fun p => p ++ [2])) rows2 = true := by
  decide +kernel

theorem image2 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA 2 7 :=
  checked_image B raw rb pass 2 input2 rows2 checked2

end Fusion196.TransitionImages
