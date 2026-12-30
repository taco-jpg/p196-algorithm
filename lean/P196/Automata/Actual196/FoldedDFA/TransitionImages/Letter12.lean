import P196.Automata.Actual196.FoldedDFA.TransitionImages.Core

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def input12 : List P := [[2], [12,11,15,12,10,12,10,6], [13,2,9,14], [17,4,10,9,4,17,13,2]]
def rows12 : List (List Trace) := [
  [
    (⟨[12,11,15,12,10,12,10,6,12,8,2,8,14,12,14,16], some 14⟩, [.r ⟨[8,2,8,14,12,14,16], some 14⟩, .f ⟨[5,4,17,4,17,9,6,10,14], some 10⟩, .f ⟨[10,9,14,10,14,9,14,1,10], some 2⟩, .f ⟨[1,1,5,6,6,5,5,6,2,3], none⟩]),
    (⟨[13,2,9,14,12,6,0,15,3], some 0⟩, [.r ⟨[6,0,15,3], some 0⟩, .f ⟨[5,4,13,1,10,7], some 0⟩, .f ⟨[10,9,6,4,0,15], some 0⟩, .f ⟨[1,0,16,10,4,6,6], none⟩, .f ⟨[2,1,13,1,9,12,12], none⟩, .f ⟨[4,3,6,4,9,5,6], none⟩]),
    (⟨[17,4,10,9,4,17,13,2,12,0,9], some 0⟩, [.r ⟨[0,9], some 0⟩, .f ⟨[5,4,1,18], some 0⟩, .f ⟨[10,8,3,16], some 2⟩, .f ⟨[1,9,11,10,9], none⟩, .f ⟨[3,9,3,2,0], none⟩])],
  [
    (⟨[13,2,9,14,12,6,0,15,3], some 0⟩, [.r ⟨[6,0,15,3], some 0⟩, .f ⟨[3,5,8,9,4,4,4,7,9,9,6,6,9,3], none⟩]),
    (⟨[17,4,10,9,4,17,13,2,12,0,9], some 0⟩, [.r ⟨[0,9], some 0⟩, .f ⟨[3,5,8,9,4,4,4,7,9,3,9,9], none⟩])],
  [
    (⟨[17,4,10,9,4,17,13,2,12,0,9], some 0⟩, [.r ⟨[0,9], some 0⟩, .f ⟨[4,6,12,4,8,3,9,9], none⟩, .f ⟨[8,13,4,9,16,6,18,18], none⟩, .f ⟨[17,6,10,9,12,14,17,18], none⟩, .f ⟨[8,14,7,1,3,8,13,17], some 18⟩, .f ⟨[17,8,15,2,6,17,7,16], some 18⟩, .f ⟨[8,16,14,8,8,14,15,14,16], none⟩, .f ⟨[17,13,9,17,17,9,12,10,14], none⟩, .f ⟨[8,12,4,8,16,8,3,4,6], some 10⟩, .f ⟨[17,4,9,17,12,17,6,8,13], some 0⟩, .f ⟨[8,12,14,7,11,11,14,14,12,4], none⟩, .f ⟨[17,5,9,16,3,4,10,10,5,9], none⟩, .f ⟨[8,13,15,6,10,7,5,2,6,14], some 18⟩, .f ⟨[17,7,11,14,0,15,10,4,13,9], some 18⟩, .f ⟨[8,15,9,7,5,6,7,5,8,4,9], none⟩, .f ⟨[17,10,9,15,10,12,14,10,16,8,18], none⟩, .f ⟨[8,9,1,6,7,4,8,6,8,15,17], some 18⟩, .f ⟨[16,18,2,12,14,8,16,12,17,11,16], some 18⟩, .f ⟨[7,16,11,5,8,13,15,10,11,10,9,16], none⟩, .f ⟨[15,13,3,11,17,7,12,2,4,2,0,14], none⟩, .f ⟨[6,10,7,5,10,15,10,5,6,6,2,5], some 10⟩, .f ⟨[13,0,15,11,1,12,1,11,12,12,4,11], some 0⟩, .f ⟨[4,4,6,8,3,4,4,3,5,6,7,6,2], none⟩])],
  []]

theorem checked12 : checkClique (input12.map (fun p => p ++ [12])) rows12 = true := by
  decide +kernel

theorem image12 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA 12 4 :=
  checked_image B raw rb pass 12 input12 rows12 checked12

end Fusion196.TransitionImages
