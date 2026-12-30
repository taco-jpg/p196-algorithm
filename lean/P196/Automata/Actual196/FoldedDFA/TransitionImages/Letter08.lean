import P196.Automata.Actual196.FoldedDFA.TransitionImages.Core

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def input8 : List P := [[], [8,9,7], [11,0,15], [12,11,7,6,1,9,14], [13,0,9]]
def rows8 : List (List Trace) := [
  [
    (⟨[8,9,7,0], some 10⟩, [.l ⟨[9,7,0], some 10⟩, .f ⟨[16,18,14,16,18,14,1], some 0⟩, .f ⟨[7,16,14,12,16,14,6,1], none⟩, .f ⟨[15,13,10,6,14,9,13,2], none⟩, .f ⟨[6,10,5,7,11,5,4,6], some 4⟩, .f ⟨[13,0,11,15,2,11,8,12], some 8⟩, .f ⟨[4,4,2,8,8,4,10,11,11], none⟩, .f ⟨[8,8,4,16,16,9,1,4,4], none⟩, .f ⟨[16,16,9,13,13,9,3,8,8], none⟩, .f ⟨[7,14,7,4,8,3,13,11,16], some 16⟩, .f ⟨[15,8,15,8,16,7,7,4,14], some 14⟩, .f ⟨[6,14,14,14,15,14,14,11,9,10], none⟩, .f ⟨[13,9,10,10,12,10,10,4,0,2], none⟩, .f ⟨[4,4,1,2,4,4,2,5,4,2], some 4⟩]),
    (⟨[11,0,15,8], none⟩, [.r ⟨[], none⟩]),
    (⟨[12,11,7,6,1,9,14,8,2], none⟩, [.r ⟨[2], none⟩]),
    (⟨[13,0,9,8,12], some 8⟩, [.r ⟨[12], some 8⟩, .f ⟨[17,4], some 18⟩, .f ⟨[8,12,13], none⟩, .f ⟨[17,5,8], none⟩, .f ⟨[8,13,13], some 16⟩, .f ⟨[17,7,8], some 14⟩, .f ⟨[8,15,15,13], none⟩, .f ⟨[17,11,12,8], none⟩, .f ⟨[8,10,5,11], some 16⟩, .f ⟨[17,0,12,3], some 14⟩, .f ⟨[8,8,3,6,8], none⟩])],
  [
    (⟨[11,0,15,8], none⟩, [.r ⟨[], none⟩]),
    (⟨[12,11,7,6,1,9,14,8,2], none⟩, [.r ⟨[2], none⟩]),
    (⟨[13,0,9,8,12], some 8⟩, [.r ⟨[12], some 8⟩, .f ⟨[16,18,14,17,4], some 18⟩, .f ⟨[7,16,14,13,12,13], none⟩, .f ⟨[15,13,10,8,6,8], none⟩, .f ⟨[6,10,5,9,14,14], some 16⟩, .f ⟨[13,0,12,9,9,10], some 14⟩, .f ⟨[4,4,3,3,0,1,6], none⟩])],
  [
    (⟨[12,11,7,6,1,9,14,8,2], none⟩, [.r ⟨[2], none⟩, .f ⟨[2,2,6,14,10], some 4⟩, .f ⟨[4,4,13,9,1], some 10⟩, .f ⟨[8,9,6,9,4], some 0⟩]),
    (⟨[13,0,9,8,12], some 8⟩, [.r ⟨[12], some 8⟩, .f ⟨[2,2,6,14,11,11], none⟩, .f ⟨[4,4,13,9,4,4], none⟩, .f ⟨[8,9,6,9,9,8], none⟩])],
  [
    (⟨[12,11,7,6,1,9,14,8,2], none⟩, [.l ⟨[2], none⟩, .f ⟨[4,4,9,17,10], some 4⟩, .f ⟨[8,9,9,15,1], some 10⟩, .f ⟨[17,9,9,10,4], some 0⟩, .f ⟨[8,8,0,1,5,4], none⟩])],
  []]

theorem checked8 : checkClique (input8.map (fun p => p ++ [8])) rows8 = true := by
  decide +kernel

theorem image8 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA 8 5 :=
  checked_image B raw rb pass 8 input8 rows8 checked8

end Fusion196.TransitionImages
