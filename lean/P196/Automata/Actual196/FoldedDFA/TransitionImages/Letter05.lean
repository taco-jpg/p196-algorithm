import P196.Automata.Actual196.FoldedDFA.TransitionImages.Core

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def input5 : List P := [[], [5,8,3,1], [6], [8,12,5,0,14,12,12,6]]
def rows5 : List (List Trace) := [
  [
    (⟨[5,10,7,4], none⟩, [.l ⟨[10,7,4], none⟩, .f ⟨[10,16,6,2,11,0,15,8], none⟩, .f ⟨[1,8,13,8,4,2,6,14], some 16⟩, .f ⟨[2,17,6,17,8,4,13,9], some 14⟩, .f ⟨[5,14,14,14,17,9,7,0], some 10⟩, .f ⟨[11,9,10,10,15,9,15,1], some 0⟩, .f ⟨[2,2,1,2,7,6,6,7,1], none⟩]),
    (⟨[5,10,7,4], none⟩, [.l ⟨[10,7,4], none⟩, .f ⟨[12,11,0,15,8], none⟩, .f ⟨[3,5,2,6,14], some 16⟩, .f ⟨[6,10,4,13,9], some 14⟩, .f ⟨[13,0,10,7,0], some 10⟩, .f ⟨[4,4,1,8,7,1], none⟩]),
    (⟨[8,12,5,0,14,12,12,6,5,3,9,9], none⟩, [.r ⟨[3,9,9], none⟩])],
  [
    (⟨[6,5,13,12,10,4,7,4,1], none⟩, [.r ⟨[13,12,10,4,7,4,1], none⟩, .f ⟨[10,16,6,2,11,7,6,1,9,14,8,2], none⟩, .f ⟨[1,8,13,8,4,9,13,7,11,4,13,10], some 4⟩, .f ⟨[2,17,6,17,9,9,6,16,2,10,7,1], some 10⟩, .f ⟨[5,14,14,14,9,9,14,12,6,0,15,3], some 0⟩, .f ⟨[11,9,10,10,0,0,10,5,13,1,10,7], some 0⟩, .f ⟨[2,2,1,2,1,0,1,6,9,5,2,8,7], none⟩]),
    (⟨[8,12,5,0,14,12,12,6,5,3,9,9], none⟩, [.r ⟨[3,9,9], none⟩])],
  [
    (⟨[8,12,5,0,14,12,12,6,5,3,9,9], none⟩, [.r ⟨[3,9,9], none⟩])],
  []]

theorem checked5 : checkClique (input5.map (fun p => p ++ [5])) rows5 = true := by
  decide +kernel

theorem image5 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA 5 4 :=
  checked_image B raw rb pass 5 input5 rows5 checked5

end Fusion196.TransitionImages
