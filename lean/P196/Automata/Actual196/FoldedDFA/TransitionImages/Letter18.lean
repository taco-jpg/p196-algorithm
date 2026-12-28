import P196.Automata.Actual196.FoldedDFA.TransitionImages.Core

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def input18 : List P := [[8,8,0,1,0], [10], [16], []]
def rows18 : List (List Trace) := [
  [
    (⟨[8,8,0,1,0,18], some 16⟩, [.l ⟨[], some 16⟩, .f ⟨[1,10,16], none⟩, .f ⟨[3,1,14], none⟩, .f ⟨[6,3,9], none⟩]),
    (⟨[8,8,0,1,0,18], some 16⟩, [.l ⟨[], some 16⟩, .f ⟨[7,16,16], none⟩, .f ⟨[15,13,14], none⟩, .f ⟨[6,10,9], some 10⟩, .f ⟨[13,1,0], some 2⟩, .f ⟨[4,5,1,2], none⟩]),
    (⟨[18,7], some 0⟩, [.r ⟨[7], some 0⟩, .f ⟨[16,16,0,2,1,16,15], some 0⟩, .f ⟨[7,14,7,2,3,8,13,6], none⟩, .f ⟨[15,8,15,4,6,17,6,13], none⟩, .f ⟨[6,14,14,10,10,14,14,10], some 8⟩, .f ⟨[13,9,10,2,2,10,10,1], some 18⟩, .f ⟨[4,4,1,3,4,3,2,2,10], none⟩, .f ⟨[8,8,2,6,8,6,4,5,1], none⟩])],
  [
    (⟨[16,18,14,1], some 0⟩, [.r ⟨[14,1], some 0⟩, .f ⟨[1,10,14,6,1], none⟩, .f ⟨[3,1,9,13,2], none⟩, .f ⟨[6,3,9,6,5], none⟩]),
    (⟨[18,7], some 0⟩, [.r ⟨[7], some 0⟩, .f ⟨[1,10,16,7], none⟩, .f ⟨[3,1,13,15], none⟩, .f ⟨[6,3,7,12], none⟩, .f ⟨[12,6,15,5], none⟩, .f ⟨[3,9,12,11], some 10⟩, .f ⟨[7,9,5,4], some 2⟩])],
  [
    (⟨[16,18,14,1], some 0⟩, [.l ⟨[14,1], some 0⟩, .f ⟨[9,14,6,1], none⟩, .f ⟨[10,4,11,7], some 2⟩, .f ⟨[1,5,6,9,9], none⟩])],
  []]

theorem checked18 : checkClique (input18.map (fun p => p ++ [18])) rows18 = true := by
  decide +kernel

theorem image18 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ImageAtLeast B.toDFA 18 4 :=
  checked_image B raw rb pass 18 input18 rows18 checked18

end Fusion196.TransitionImages
