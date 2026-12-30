import P196.Automata.Actual196.FoldedDFA.TransitionImages.Core

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def input7 : List P := [[1], [5,10], [6,5,13,12,10,4], [], [7], [8,9], [9,16], [15,8,15,4]]
def rows7 : List (List Trace) := [
  [
    (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩]),
    (⟨[6,5,13,12,10,4,7,4,1], none⟩, [.r ⟨[4,1], none⟩]),
    (⟨[1,7,11,10], none⟩, [.l ⟨[11,10], none⟩, .f ⟨[15,3,2], none⟩, .f ⟨[6,9,5], some 4⟩]),
    (⟨[1,7,11,10], none⟩, [.l ⟨[11,10], none⟩, .f ⟨[14,15,3,2], none⟩, .f ⟨[5,11,9,5], some 4⟩, .f ⟨[11,2,9,11], some 8⟩, .f ⟨[2,4,12,1,10], none⟩, .f ⟨[4,9,4,4,1], none⟩]),
    (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩, .f ⟨[2,14,1], some 0⟩, .f ⟨[5,8,3], some 0⟩]),
    (⟨[9,16,7], none⟩, [.r ⟨[], none⟩]),
    (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[9,7], none⟩])],
  [
    (⟨[6,5,13,12,10,4,7,4,1], none⟩, [.r ⟨[4,1], none⟩, .f ⟨[11,0,15,8,2], none⟩, .f ⟨[2,2,6,14,10], some 4⟩, .f ⟨[4,4,13,9,1], some 10⟩, .f ⟨[8,9,6,9,4], some 0⟩]),
    (⟨[5,10,7,4], none⟩, [.l ⟨[4], none⟩]),
    (⟨[5,10,7,4], none⟩, [.l ⟨[4], none⟩]),
    (⟨[5,10,7,4], none⟩, [.l ⟨[4], none⟩]),
    (⟨[5,10,7,4], none⟩, [.l ⟨[4], none⟩, .f ⟨[10,6,14,11], some 8⟩, .f ⟨[1,7,11,7,10], none⟩, .f ⟨[2,15,2,16,1], none⟩, .f ⟨[5,10,6,12,3], none⟩, .f ⟨[11,0,14,4,7], none⟩, .f ⟨[2,2,5,9,11], some 14⟩, .f ⟨[4,4,11,9,3], some 10⟩, .f ⟨[8,9,2,9,8], some 0⟩]),
    (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[9,7], none⟩, .f ⟨[11,0,15,18,14], none⟩, .f ⟨[2,2,6,15,14], some 10⟩, .f ⟨[4,4,13,11,10], some 2⟩, .f ⟨[8,9,7,4,1], some 6⟩])],
  [
    (⟨[6,5,13,12,10,4,7,4,1], none⟩, [.l ⟨[4,1], none⟩]),
    (⟨[6,5,13,12,10,4,7,4,1], none⟩, [.l ⟨[4,1], none⟩]),
    (⟨[6,5,13,12,10,4,7,4,1], none⟩, [.l ⟨[4,1], none⟩]),
    (⟨[6,5,13,12,10,4,7,4,1], none⟩, [.l ⟨[4,1], none⟩, .f ⟨[10,6,14,11,5], some 2⟩, .f ⟨[1,7,11,7,7,7], none⟩, .f ⟨[2,15,2,15,14,14], none⟩, .f ⟨[5,10,6,11,10,10], none⟩, .f ⟨[11,0,14,3,2,2], none⟩, .f ⟨[2,2,5,8,5,4], some 4⟩]),
    (⟨[6,5,13,12,10,4,7,4,1], none⟩, [.l ⟨[4,1], none⟩, .f ⟨[6,14,14,10,11,11,5], some 2⟩, .f ⟨[13,9,10,2,4,3,11], some 4⟩, .f ⟨[4,4,1,3,6,7,5,6], none⟩])],
  [
    (⟨[7], some 18⟩, [.l ⟨[], some 18⟩, .f ⟨[14,15], some 16⟩, .f ⟨[5,11,13], none⟩, .f ⟨[11,3,8], none⟩, .f ⟨[2,5,11], some 16⟩, .f ⟨[4,11,3], some 14⟩, .f ⟨[9,2,8], some 8⟩]),
    (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩, .f ⟨[14,1], some 0⟩, .f ⟨[5,6,1], none⟩]),
    (⟨[9,16,7], none⟩, [.r ⟨[], none⟩]),
    (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[9,7], none⟩])],
  [
    (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩, .f ⟨[14,14,1], some 0⟩, .f ⟨[5,10,6,1], none⟩, .f ⟨[11,0,13,2], none⟩, .f ⟨[2,2,4,6], some 4⟩]),
    (⟨[9,16,7], none⟩, [.r ⟨[], none⟩]),
    (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[9,7], none⟩])],
  [
    (⟨[9,16,7], none⟩, [.r ⟨[], none⟩]),
    (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[9,7], none⟩])],
  [
    (⟨[9,16,7], none⟩, [.l ⟨[], none⟩, .f ⟨[6,14,14,10,11], some 14⟩, .f ⟨[13,9,10,2,4], some 10⟩, .f ⟨[4,4,1,3,6,5], none⟩])],
  []]

theorem checked7 : checkClique (input7.map (fun p => p ++ [7])) rows7 = true := by
  decide +kernel

theorem image7 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA 7 8 :=
  checked_image B raw rb pass 7 input7 rows7 checked7

end Fusion196.TransitionImages
