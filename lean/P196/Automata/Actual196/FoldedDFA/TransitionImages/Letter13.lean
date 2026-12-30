import P196.Automata.Actual196.FoldedDFA.TransitionImages.Core

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def input13 : List P := [[4,4], [4,4,13,9], [8,8,2,6,13,9,0], [], [15], [15,13,9]]
def rows13 : List (List Trace) := [
  [
    (⟨[4,4,13,9], some 14⟩, [.l ⟨[9], some 14⟩, .f ⟨[8,9,7,0,8,0], some 10⟩, .f ⟨[16,18,14,0,16,1], some 0⟩, .f ⟨[7,16,14,5,7,8,1], none⟩, .f ⟨[15,13,9,11,14,16,2], none⟩, .f ⟨[6,10,4,2,7,12,9], some 4⟩, .f ⟨[13,0,9,4,15,4,9], some 10⟩, .f ⟨[4,4,9,13,10,10,14,0], none⟩, .f ⟨[8,9,9,7,2,2,9,1], none⟩]),
    (⟨[8,8,2,6,13,9,0,13], none⟩, [.r ⟨[], none⟩, .f ⟨[8,9,7], none⟩]),
    (⟨[4,4,13,9], some 14⟩, [.l ⟨[9], some 14⟩, .f ⟨[4,4,5], none⟩]),
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[9,13,2], none⟩, .f ⟨[8,9,7,0,7,5], none⟩]),
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[2], none⟩, .f ⟨[8,9,6,5], none⟩])],
  [
    (⟨[8,8,2,6,13,9,0,13], none⟩, [.r ⟨[], none⟩, .f ⟨[8,9,7,0,8], none⟩]),
    (⟨[13,7], none⟩, [.r ⟨[7], none⟩, .f ⟨[8,9,7,0,7,15], none⟩, .f ⟨[16,18,14,0,15,11], none⟩, .f ⟨[7,16,14,5,6,8], some 4⟩, .f ⟨[15,13,9,11,12,16], some 8⟩, .f ⟨[6,10,4,2,5,10,15], none⟩, .f ⟨[13,0,9,4,11,1,12], none⟩, .f ⟨[4,4,9,13,6,3,4], some 6⟩, .f ⟨[8,9,9,6,13,6,8], some 12⟩, .f ⟨[16,18,18,13,6,13,17], some 4⟩, .f ⟨[7,16,18,13,10,10,12,12], none⟩, .f ⟨[15,13,18,8,2,2,6,6], none⟩, .f ⟨[6,10,13,17,10,4,8,12], some 12⟩, .f ⟨[13,1,8,16,1,9,17,5], some 6⟩, .f ⟨[4,5,9,15,8,11,7,13,11], none⟩, .f ⟨[8,11,9,10,18,2,16,7,4], none⟩, .f ⟨[17,3,0,2,17,6,12,15,8], none⟩, .f ⟨[8,11,3,2,10,14,9,9,14], some 16⟩, .f ⟨[17,2,7,5,1,10,0,0,10], some 14⟩, .f ⟨[8,10,9,12,6,2,1,0,1,6], none⟩, .f ⟨[17,1,0,5,13,4,2,0,2,12], none⟩, .f ⟨[8,9,1,5,9,8,6,2,2,5], some 6⟩]),
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[9,13,2], none⟩, .f ⟨[8,9,7,0,8,0,7,5], none⟩]),
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[2], none⟩, .f ⟨[8,9,7,0,7,5], none⟩])],
  [
    (⟨[8,8,2,6,13,9,0,13], none⟩, [.l ⟨[], none⟩, .f ⟨[4], some 8⟩]),
    (⟨[8,8,2,6,13,9,0,13], none⟩, [.l ⟨[], none⟩, .f ⟨[6,10], some 8⟩, .f ⟨[13,0], some 18⟩, .f ⟨[4,4,9], none⟩]),
    (⟨[8,8,2,6,13,9,0,13], none⟩, [.l ⟨[], none⟩, .f ⟨[6,10,4,4], some 8⟩, .f ⟨[13,0,9,8], some 16⟩, .f ⟨[4,4,9,17,15], none⟩, .f ⟨[8,9,9,15,12], none⟩, .f ⟨[17,9,9,11,6], none⟩, .f ⟨[8,8,0,2,8], some 12⟩, .f ⟨[16,16,0,4,17], some 4⟩, .f ⟨[7,14,7,4,12,12], none⟩, .f ⟨[15,8,15,9,5,6], none⟩, .f ⟨[6,14,14,5,15,11], some 12⟩, .f ⟨[13,9,9,12,11,4], some 6⟩, .f ⟨[4,4,0,3,5,6,10], none⟩, .f ⟨[8,8,0,6,10,13,1], none⟩, .f ⟨[16,16,0,13,1,7,3], none⟩, .f ⟨[7,14,7,4,5,8,10], some 6⟩, .f ⟨[15,8,15,8,10,17,0], some 14⟩, .f ⟨[6,14,14,14,9,9,8,5], none⟩, .f ⟨[13,9,10,9,9,9,17,10], none⟩, .f ⟨[4,4,1,1,0,0,8,9], some 2⟩])],
  [
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[9,13,2], none⟩, .f ⟨[4,4,4,6], some 4⟩]),
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[2], none⟩, .f ⟨[4,6], some 4⟩])],
  [
    (⟨[15,13,9,13,2], none⟩, [.r ⟨[2], none⟩, .f ⟨[6,10,6], some 4⟩, .f ⟨[13,0,13], some 8⟩, .f ⟨[4,4,4,12], none⟩, .f ⟨[8,8,9,5], none⟩])],
  []]

theorem checked13 : checkClique (input13.map (fun p => p ++ [13])) rows13 = true := by
  decide +kernel

theorem image13 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA 13 6 :=
  checked_image B raw rb pass 13 input13 rows13 checked13

end Fusion196.TransitionImages
