import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.Core

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def bannedJd : List P := [[], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [13], [15], [16], [17], [18], [1,7], [2,2], [4,4], [6,10], [8,9], [9,16], [10,6], [13,0], [1,7,11], [2,2,6], [4,4,13], [5,10,7], [6,10,4], [7,16,14], [8,9,7], [15,8,15], [16,18,14], [4,4,13,9], [7,16,14,6], [8,9,9,15], [16,18,14,1], [17,9,9,10], [6,14,14,10,11,16], [17,9,9,10,9,8], [11,0,15], [12], [11,0], [8,9,9,15,4,4], [10,6,14], [13,7], [18,7], [5,10], [6,10,4,4,6], [11], [5,2], [15,13,9,13]]
def directJd : List Trace := [
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[1], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[3], some 0⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[5], some 0⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[7], some 0⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[9], some 0⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[11], some 0⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[13], some 0⟩, .f ⟨[4,4], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[15], some 0⟩, .f ⟨[6,6], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[17], some 0⟩, .f ⟨[8,8], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[10,0], none⟩, .f ⟨[1,1], some 0⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[1,2], none⟩]),
  (⟨[13,7], none⟩, [.r ⟨[7], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[6,7], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[7,8], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[8,9], none⟩]),
  (⟨[18,7], some 0⟩, [.r ⟨[7], some 0⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[2,15], some 0⟩, .f ⟨[5,10], some 2⟩, .f ⟨[11,0], some 6⟩, .f ⟨[2,2,6], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[4,5], some 0⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[8,9], some 0⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,4,6], some 4⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[7,0], some 10⟩, .f ⟨[18,6,14,1], some 0⟩, .f ⟨[9,15,11,6,1], none⟩, .f ⟨[10,5,8,8,7], some 2⟩, .f ⟨[1,6,13,16,15,9], none⟩, .f ⟨[2,13,7,14,12,0], none⟩, .f ⟨[5,6,16,9,5,1], none⟩, .f ⟨[10,13,12,9,11,2], none⟩, .f ⟨[1,5,7,3,2,4], some 4⟩]),
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[1,7,7], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[4,4,1], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[2,15,3], some 2⟩, .f ⟨[5,10,7], some 4⟩, .f ⟨[11,0,15], some 8⟩, .f ⟨[2,2,6,14], none⟩, .f ⟨[4,4,13,9], none⟩, .f ⟨[8,9,7,0], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[4,4,13], some 0⟩, .f ⟨[8,9,6], some 2⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[8,9,7], some 2⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[16,18,15], some 0⟩, .f ⟨[7,16,15,6], none⟩, .f ⟨[15,13,11,13], none⟩, .f ⟨[6,10,6,6], some 8⟩, .f ⟨[13,0,13,12], some 16⟩, .f ⟨[4,4,4,7,10], none⟩, .f ⟨[8,8,8,15,1], none⟩, .f ⟨[16,16,17,10,3], none⟩, .f ⟨[7,14,15,9,4], some 6⟩, .f ⟨[15,9,11,9,9], some 12⟩, .f ⟨[6,6,2,2,0,3], none⟩]),
  (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[4,7,9,7], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[8,9,7,0], some 2⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[13,9,10,2,4,14], some 2⟩, .f ⟨[4,4,1,3,6,9,7], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩]),
  (⟨[11,0,15,8], none⟩, [.r ⟨[8], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[3,4], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[2,2,1], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[1,7,11,6], none⟩, .f ⟨[2,15,2,13], none⟩, .f ⟨[5,10,6,7], none⟩, .f ⟨[11,0,13,14], none⟩, .f ⟨[2,2,4,9], some 10⟩, .f ⟨[4,4,9,9], some 0⟩]),
  (⟨[13,7], none⟩, [.r ⟨[], none⟩]),
  (⟨[18,7], some 0⟩, [.r ⟨[], some 0⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[7,4], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[], some 4⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[2,3], none⟩]),
  (⟨[9,3], some 10⟩, [.l ⟨[], some 10⟩, .f ⟨[10,5], some 0⟩, .f ⟨[1,6,5], none⟩]),
  (⟨[15,13,9,13,2], none⟩, [.r ⟨[2], none⟩])]

theorem directJd_checked :
    testRow starts [9,3] bannedJd directJd = true := by
  decide +kernel

end Fusion196.FortySix
