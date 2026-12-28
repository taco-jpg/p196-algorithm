import P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.Core

namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def bannedSh : List P := [[], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [13], [15], [16], [17], [18], [1,7], [2,2], [4,4], [6,10], [8,9], [9,16], [10,6], [13,0], [1,7,11], [2,2,6], [4,4,13], [5,10,7], [6,10,4], [7,16,14], [8,9,7], [15,8,15], [16,18,14], [4,4,13,9], [7,16,14,6], [8,9,7,0], [8,9,9,15], [17,9,9,10], [6,14,14,10,11,16], [17,9,9,10,9,8], [11,0,15], [12], [11,0], [7,14,7,2,3], [8,9,9,15,4,4], [10,6,14], [13,7], [5,10], [11], [5,2], [15,13,9,13]]
def directSh : List Trace := [
  (⟨[7], some 18⟩, [.r ⟨[7], some 18⟩, .f ⟨[9,16,14,16], none⟩, .f ⟨[10,6,12,12], some 14⟩, .f ⟨[1,7,9,6,8], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[1,1], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[4,4], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[6,6], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[7,7], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[8,8], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[9,9], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[13,0], some 2⟩, .f ⟨[4,4,2], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩, .f ⟨[9,16,14], some 14⟩, .f ⟨[10,6,12,10], none⟩, .f ⟨[1,7,9,4], some 2⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[1,7,6], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[4,4,0], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[2,15,2], some 2⟩, .f ⟨[5,10,5], some 4⟩, .f ⟨[11,0,11], some 8⟩, .f ⟨[2,2,2,10], none⟩, .f ⟨[4,4,5,1], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[8,9,6], some 2⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[11,0,15], some 0⟩, .f ⟨[2,2,6,6], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[13,0,9], some 0⟩, .f ⟨[4,4,9,9], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩, .f ⟨[9,16,13,7], some 2⟩, .f ⟨[10,6,11,11,9], none⟩, .f ⟨[1,7,8,4,2], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[6,14,14,6], none⟩, .f ⟨[13,9,9,13], none⟩, .f ⟨[4,4,0,4], some 8⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[7,16,14,5], none⟩, .f ⟨[15,13,9,11], none⟩, .f ⟨[6,10,4,2], some 4⟩, .f ⟨[13,0,9,4], some 8⟩, .f ⟨[4,4,9,13,12], none⟩, .f ⟨[8,9,9,7,6], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[8,9,6,9], some 2⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[15,13,9,13], some 0⟩, .f ⟨[6,10,4,4,4], none⟩, .f ⟨[13,0,9,8,8], none⟩, .f ⟨[4,4,9,17,16], some 16⟩, .f ⟨[8,9,9,15,14], some 14⟩, .f ⟨[17,9,9,11,10], some 10⟩, .f ⟨[8,8,0,2,3,2], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[17,9,9,10], some 2⟩, .f ⟨[8,8,0,1,3], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[8,8,0,1,1], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[13,9,10,2,4,13], some 2⟩, .f ⟨[4,4,1,3,6,8,6], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩, .f ⟨[9,16], some 14⟩, .f ⟨[10,6,12], none⟩, .f ⟨[1,7,9], some 6⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[2,2,6,6], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[3,3], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[15,8,15,4,6], some 0⟩, .f ⟨[6,14,14,10,10,6], none⟩, .f ⟨[13,9,10,2,1,13], none⟩, .f ⟨[4,4,1,3,3,5], some 8⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[], none⟩, .f ⟨[9,16], some 14⟩, .f ⟨[10,6,12], none⟩, .f ⟨[1,7,9], some 6⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[], some 14⟩, .f ⟨[9,16,12], none⟩, .f ⟨[10,6,10], some 6⟩, .f ⟨[1,7,7,7], none⟩]),
  (⟨[13,7], none⟩, [.r ⟨[], none⟩, .f ⟨[9,16], some 14⟩, .f ⟨[10,6,12], none⟩, .f ⟨[1,7,9], some 6⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[11,0], some 2⟩, .f ⟨[2,2,2], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[6,10,4,4,4], none⟩, .f ⟨[13,0,9,8,8], none⟩, .f ⟨[4,4,9,17,16], some 16⟩, .f ⟨[8,9,9,15,14], some 14⟩, .f ⟨[17,9,9,11,10], some 10⟩, .f ⟨[8,8,0,2,3,2], none⟩])]

theorem directSh_checked :
    testRow starts [18,7] bannedSh directSh = true := by
  decide +kernel

end Fusion196.FortySix
