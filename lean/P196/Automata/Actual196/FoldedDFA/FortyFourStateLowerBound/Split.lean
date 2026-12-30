import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.LowerBound

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def exceptA (a : P) : Bool := a == [6,14,14,10,11,16]
def exceptB (a : P) : Bool := a == [9,16] || a == [5,10,7]

def extraData0 : List Trace := [
  (⟨[4,11], some 14⟩, [.r ⟨[4,11], some 14⟩,.f ⟨[2,2,4,6,7], none⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[7,11,10], none⟩,.f ⟨[2,2,7,9,3], some 2⟩]),
  (⟨[2,15,3,2], none⟩, [.r ⟨[15,3,2], none⟩,.f ⟨[2,2,6,9,5], some 4⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[15,8], none⟩,.f ⟨[7,10,17], none⟩,.f ⟨[15,1,16], none⟩,.f ⟨[6,7,8], some 14⟩,.f ⟨[12,14,17], some 8⟩,.f ⟨[3,8,13,16], none⟩,.f ⟨[6,17,7,14], none⟩,.f ⟨[13,14,16,9], none⟩,.f ⟨[4,9,12,7], some 0⟩,.f ⟨[9,9,4,15], some 0⟩,.f ⟨[18,18,9,10], some 2⟩,.f ⟨[9,18,9,1,3], none⟩,.f ⟨[10,8,8,11,4], some 6⟩,.f ⟨[1,9,16,10,6,10], none⟩,.f ⟨[3,9,13,1,14,1], none⟩,.f ⟨[7,9,6,4,8,3], none⟩]),
  (⟨[4,11], some 14⟩, [.r ⟨[11], some 14⟩,.f ⟨[2,2,2,7], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[15,8], none⟩,.f ⟨[11,10,17], none⟩,.f ⟨[2,3,9], some 16⟩,.f ⟨[4,7,9], some 12⟩,.f ⟨[8,15,9], some 4⟩,.f ⟨[17,10,9], some 10⟩,.f ⟨[8,9,1,1], none⟩]),
  (⟨[6,13], none⟩, [.r ⟨[13], none⟩,.f ⟨[2,2,4], some 8⟩]),
  (⟨[7], some 18⟩, [.r ⟨[], some 18⟩,.f ⟨[2,2,9], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[15,8], none⟩,.f ⟨[17,10,17], none⟩,.f ⟨[8,9,9], some 16⟩,.f ⟨[17,9,9], some 12⟩,.f ⟨[8,8,0,3], none⟩]),
  (⟨[9,3], some 10⟩, [.r ⟨[3], some 10⟩,.f ⟨[2,2,3,4], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[6,14], some 14⟩,.f ⟨[2,2,6,11,10], none⟩,.f ⟨[4,4,13,3,2], none⟩,.f ⟨[8,9,6,7,4], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[15,8], none⟩,.f ⟨[4,10,14], some 16⟩,.f ⟨[9,1,10], some 14⟩,.f ⟨[18,3,1], some 10⟩,.f ⟨[9,12,4,2], none⟩,.f ⟨[10,2,7,6], some 4⟩,.f ⟨[1,3,9,13,10], none⟩,.f ⟨[2,7,9,7,2], none⟩]),
  (⟨[15], some 16⟩, [.r ⟨[], some 16⟩,.f ⟨[2,2,7], none⟩]),
  (⟨[16,16,0,2,1,17], some 14⟩, [.r ⟨[16,0,2,1,17], some 14⟩,.f ⟨[2,2,7,7,2,3,9,13], none⟩,.f ⟨[4,4,14,14,4,7,9,7], none⟩,.f ⟨[8,9,9,9,9,14,18,14], none⟩,.f ⟨[17,9,9,9,9,9,18,10], none⟩,.f ⟨[8,8,0,0,0,0,9,10], some 2⟩,.f ⟨[16,16,0,0,0,1,9,0], some 6⟩,.r ⟨[16,0,0,0,1,9,0], some 6⟩,.f ⟨[2,2,7,7,0,0,1,10,9,6], none⟩,.f ⟨[4,4,14,14,0,0,3,0,9,13], none⟩,.f ⟨[8,9,9,9,1,0,6,1,9,7], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[15,8], none⟩,.f ⟨[8,14,14], some 16⟩,.f ⟨[17,9,10], some 14⟩,.f ⟨[8,8,1,6], none⟩]),
  (⟨[18,7], some 0⟩, [.r ⟨[7], some 0⟩,.f ⟨[2,2,7,7], none⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[11,10], none⟩,.f ⟨[2,2,2,3], some 2⟩]),
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[6,14], some 16⟩,.f ⟨[2,2,6,11,12], none⟩,.r ⟨[6,11,12], none⟩,.f ⟨[2,2,6,8,5], some 6⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[13,9], some 14⟩,.f ⟨[2,2,4,4,5], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,4,6], some 4⟩,.f ⟨[2,2,4,8,10,10], none⟩,.f ⟨[4,4,8,17,1,2], none⟩,.f ⟨[8,8,17,14,3,4], none⟩,.f ⟨[16,17,15,9,7,8], none⟩,.f ⟨[7,15,14,5,17,15], some 16⟩,.f ⟨[15,11,9,12,15,12], some 14⟩,.f ⟨[6,8,2,3,9,9,8], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[7,0], some 10⟩,.f ⟨[2,2,7,7,1], none⟩]),
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩,.f ⟨[2,2,7], some 14⟩,.f ⟨[4,4,15], some 8⟩,.f ⟨[8,9,10], some 18⟩,.f ⟨[17,9,1], some 18⟩,.f ⟨[8,7,11,10], none⟩,.f ⟨[16,15,3,2], none⟩,.f ⟨[7,13,9,5], some 4⟩,.f ⟨[15,6,9,11], some 8⟩,.f ⟨[6,12,16,1,10], none⟩,.f ⟨[13,5,13,4,1], none⟩,.f ⟨[4,9,9,8,5], some 2⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[14], some 14⟩,.f ⟨[2,2,5,10], none⟩,.f ⟨[4,4,11,1], none⟩,.f ⟨[8,9,2,3], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[15,8], none⟩,.f ⟨[4,4,6,14], some 16⟩,.f ⟨[8,8,13,9], some 14⟩,.f ⟨[16,17,7,0], some 10⟩,.f ⟨[7,15,15,7,1], none⟩,.f ⟨[15,11,11,15,2], none⟩,.f ⟨[6,8,4,8,8], some 4⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[10], none⟩,.f ⟨[2,2,1], some 2⟩]),
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[14], some 16⟩,.f ⟨[2,2,5,12], none⟩,.f ⟨[4,4,11,5], none⟩,.f ⟨[8,9,2,11], none⟩,.f ⟨[16,18,5,3], none⟩,.f ⟨[7,16,14,8], some 6⟩,.f ⟨[15,13,9,17], some 12⟩,.f ⟨[6,10,4,8,11], none⟩,.f ⟨[13,0,9,17,3], none⟩,.f ⟨[4,4,10,7,11], some 6⟩,.f ⟨[8,9,0,16,2], some 14⟩,.f ⟨[16,18,1,12,6], some 8⟩,.f ⟨[7,16,10,4,9,14], none⟩,.f ⟨[15,13,1,10,9,9], none⟩,.f ⟨[6,10,5,2,1,0], some 0⟩,.f ⟨[13,0,11,4,2,0], some 0⟩,.f ⟨[4,4,2,6,6,2,0], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[9], some 14⟩,.f ⟨[2,2,10,4], none⟩,.f ⟨[4,5,0,9], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩,.f ⟨[2,2,4], some 8⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩,.f ⟨[2,2,4,10,10], none⟩,.f ⟨[4,4,9,1,2], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩,.f ⟨[2,2,6,7], some 2⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩,.f ⟨[2,2,0,1], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[15,8], none⟩,.f ⟨[6,14,14,12,14], some 16⟩,.f ⟨[13,9,10,6,10], some 14⟩,.f ⟨[4,4,1,7,7,6], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩,.f ⟨[2,2,1,1], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[], some 14⟩,.f ⟨[2,2,5], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩,.f ⟨[2,2,1], some 2⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩,.f ⟨[2,2,1], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩,.f ⟨[2,2,4,8], some 8⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩,.f ⟨[2,2,9,17], some 16⟩,.f ⟨[4,5,9,15], some 14⟩,.f ⟨[8,11,9,11], some 10⟩,.f ⟨[17,3,0,4], some 2⟩,.f ⟨[8,11,3,4,6], none⟩,.f ⟨[17,2,7,8,12], none⟩,.f ⟨[8,10,9,15,11], some 6⟩,.f ⟨[17,1,0,12,3], some 14⟩,.f ⟨[8,9,1,3,6,8], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩])]
theorem extraChecked0 :
    testRow (⟨[7], some 18⟩ :: firstWords) [11,0] (anchors.filter (fun v => !exceptA v)) extraData0 = true := by
  decide +kernel
theorem extraSep0 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ anchors.filter (fun v => !exceptA v), sep M [11,0] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ extraChecked0

def extraData1 : List Trace := [
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[1,9], some 16⟩,.f ⟨[3,9], some 12⟩,.f ⟨[7,9], some 4⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[4,12], some 16⟩,.f ⟨[9,5], some 14⟩,.f ⟨[18,11], some 8⟩,.f ⟨[9,11,10], none⟩,.f ⟨[10,1,3], some 2⟩,.f ⟨[1,2,4,5], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[6,14], some 16⟩,.f ⟨[13,9], some 14⟩,.f ⟨[4,4,5], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[7,15], some 16⟩,.f ⟨[15,11], some 14⟩,.f ⟨[6,8,7], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[8,16], some 16⟩,.f ⟨[17,13], some 14⟩,.r ⟨[13], some 14⟩,.f ⟨[2,2,6,10,9], none⟩,.f ⟨[4,4,13,1,0], none⟩,.f ⟨[8,9,6,3,0], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[9,17], some 16⟩,.f ⟨[10,7,15], none⟩,.f ⟨[1,8,13], some 12⟩,.f ⟨[2,17,7], some 6⟩,.f ⟨[5,14,15], some 12⟩,.f ⟨[11,9,12], some 6⟩,.f ⟨[2,2,3,9], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[13,0,17], none⟩,.f ⟨[4,4,8], some 16⟩,.f ⟨[8,8,17], some 12⟩,.f ⟨[16,17,15], some 6⟩,.f ⟨[7,15,14,12], none⟩,.f ⟨[15,11,10,6], none⟩,.f ⟨[6,8,3,7], some 12⟩,.f ⟨[12,16,6,15], some 4⟩,.f ⟨[3,10,13,12,10], none⟩,.f ⟨[7,1,8,6,2], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[14], some 14⟩,.f ⟨[2,2,6,11,10], none⟩,.f ⟨[4,4,13,3,2], none⟩,.f ⟨[8,9,6,7,4], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[4,4,8], some 16⟩,.f ⟨[8,8,17], some 12⟩,.f ⟨[16,17,15], some 6⟩,.f ⟨[7,15,14,12], none⟩,.f ⟨[15,11,10,6], none⟩,.f ⟨[6,8,3,7], some 12⟩,.f ⟨[12,16,6,15], some 4⟩,.f ⟨[3,10,13,12,10], none⟩,.f ⟨[7,1,8,6,2], none⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[10], none⟩,.f ⟨[2,2,6,7], some 2⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[9], some 14⟩,.f ⟨[2,2,6,6,5], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩,.f ⟨[2,2,6,10,10,10], none⟩,.f ⟨[4,4,13,1,2,2], none⟩,.f ⟨[8,9,6,3,4,4], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[15,13,9,17], none⟩,.f ⟨[6,10,4,8], some 16⟩,.f ⟨[13,0,9,17], some 12⟩,.f ⟨[4,4,10,7,11], none⟩,.f ⟨[8,9,0,16,3], none⟩,.f ⟨[16,18,1,12,7], none⟩,.f ⟨[7,16,10,4,10], some 14⟩,.f ⟨[15,13,1,10,1], some 10⟩,.f ⟨[6,10,5,2,2,2], none⟩,.f ⟨[13,0,11,4,4,4], none⟩,.f ⟨[4,4,2,6,8,8], some 8⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[6,14,14,14], some 16⟩,.f ⟨[13,9,10,10], some 14⟩,.f ⟨[4,4,1,2,6], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩,.f ⟨[2,2,6,7,1], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[], some 14⟩,.f ⟨[2,2,6,11], none⟩,.f ⟨[4,4,13,3], none⟩,.f ⟨[8,9,6,7], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩,.f ⟨[2,2,6,7], some 2⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[17,9,9,10,17], none⟩,.f ⟨[8,8,0,1,9], some 16⟩,.f ⟨[16,16,0,3,9], some 12⟩,.f ⟨[7,14,7,3,13,2], none⟩,.f ⟨[15,8,15,7,6,5], none⟩,.f ⟨[6,14,14,13,13,11], some 10⟩,.f ⟨[13,9,10,8,8,4], some 2⟩,.f ⟨[4,4,1,9,16,12,6], none⟩,.f ⟨[8,8,3,9,13,5,13], none⟩,.f ⟨[16,16,7,9,6,12,7], none⟩,.f ⟨[7,14,14,16,15,9,10], some 14⟩,.f ⟨[15,9,10,14,12,0,2], some 10⟩,.f ⟨[6,6,1,6,8,3,2,3], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩,.f ⟨[2,2,6,6], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[8,8,0,1,9], some 16⟩,.f ⟨[16,16,0,3,9], some 12⟩,.f ⟨[7,14,7,3,13,2], none⟩,.f ⟨[15,8,15,7,6,5], none⟩,.f ⟨[6,14,14,13,13,11], some 10⟩,.f ⟨[13,9,10,8,8,4], some 2⟩,.f ⟨[4,4,1,9,16,12,6], none⟩,.f ⟨[8,8,3,9,13,5,13], none⟩,.f ⟨[16,16,7,9,6,12,7], none⟩,.f ⟨[7,14,14,16,15,9,10], some 14⟩,.f ⟨[15,9,10,14,12,0,2], some 10⟩,.f ⟨[6,6,1,6,8,3,2,3], none⟩]),
  (⟨[6,14,14,10,11,16,16], some 14⟩, [.r ⟨[16], some 14⟩,.f ⟨[2,2,6,13,12], none⟩,.f ⟨[4,4,13,7,6], none⟩,.f ⟨[8,9,6,15,12], none⟩,.f ⟨[16,18,13,11,6], none⟩,.f ⟨[7,16,13,6,8], some 12⟩,.f ⟨[15,13,7,13,17], some 4⟩,.f ⟨[6,10,11,11,12,12], none⟩,.f ⟨[13,1,4,4,6,6], none⟩,.f ⟨[4,5,5,8,10,12], some 12⟩,.f ⟨[8,10,10,17,1,6], some 6⟩,.f ⟨[17,1,2,15,3,12], some 12⟩,.f ⟨[8,9,3,8,9,6,6], none⟩]),
  (⟨[11,0,15,8], none⟩, [.l ⟨[8], none⟩,.f ⟨[8,8,0,1,0,18,16], some 16⟩,.f ⟨[16,16,0,2,1,17,14], some 14⟩,.f ⟨[7,14,7,2,3,9,13,10], none⟩,.f ⟨[15,8,15,4,7,9,7,2], none⟩,.f ⟨[6,14,14,10,11,16,16,9], some 4⟩,.f ⟨[13,9,10,2,4,14,13,9], some 10⟩,.f ⟨[4,4,1,3,6,9,9,4,1], none⟩])]
theorem extraChecked1 :
    testRow (⟨[7], some 18⟩ :: firstWords) [11,0,15] (anchors.filter (fun v => !exceptB v)) extraData1 = true := by
  decide +kernel
theorem extraSep1 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ anchors.filter (fun v => !exceptB v), sep M [11,0,15] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ extraChecked1

def extraData2 : List Trace := [
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩,.f ⟨[13,9,10,2,4,14,11,15], none⟩,.f ⟨[4,4,1,3,6,9,7,8], some 12⟩,.f ⟨[8,8,2,6,12,18,14,17], some 4⟩,.f ⟨[16,16,4,13,5,18,10,15], some 10⟩,.f ⟨[7,14,11,8,9,14,10,7,7], none⟩,.f ⟨[15,9,3,18,9,9,1,15,14], none⟩,.f ⟨[6,5,13,12,8,9,11,7,11], some 10⟩,.f ⟨[12,11,7,5,18,9,2,16,3], some 2⟩,.f ⟨[3,5,9,12,14,8,12,9,10,5], none⟩,.f ⟨[6,11,9,5,9,18,5,0,1,11], none⟩,.f ⟨[13,2,9,12,9,16,11,0,3,3], none⟩,.f ⟨[4,6,12,2,3,7,9,2,3,6], some 6⟩,.f ⟨[8,13,4,5,6,14,18,4,6,12], some 12⟩,.f ⟨[17,6,9,10,13,9,17,9,13,5], some 6⟩,.f ⟨[8,14,16,0,5,4,8,8,4,9,11], none⟩,.f ⟨[17,9,13,1,10,8,16,16,9,9,3], none⟩,.f ⟨[8,8,4,5,2,9,15,14,6,9,13], some 6⟩,.f ⟨[16,16,8,10,5,9,11,9,14,9,6], some 14⟩,.f ⟨[7,14,15,9,6,15,1,2,5,4,16,11], none⟩,.f ⟨[15,9,11,9,14,10,3,4,10,9,13,4], none⟩,.f ⟨[6,6,2,2,5,6,4,7,5,1,4,8], some 8⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩,.f ⟨[13,9,10,2,4,14,11,9], none⟩,.f ⟨[4,4,1,3,6,9,7,2], some 0⟩])]
theorem extraChecked2 :
    testRow (⟨[7], some 18⟩ :: firstWords) [6,14,14,10,11,16,15] (anchors.filter (exceptB)) extraData2 = true := by
  decide +kernel
theorem extraSep2 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ anchors.filter (exceptB), sep M [6,14,14,10,11,16,15] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ extraChecked2

/-- Either [11,0] is already a fresh state or both possible representatives
    agree after appending 15. The resulting common state must then be fresh. -/
theorem any_actual196_invariant_needs_42_states {N : Nat}
    (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) : 42 ≤ N := by
  have hp := separated M hc hs hseed
  by_cases h : M.run M.start [11,0] = M.run M.start [6,14,14,10,11,16]
  · apply size_bound M ([11,0,15] :: anchors)
    refine List.pairwise_cons.mpr ⟨?_, hp⟩
    intro b hb
    by_cases h2 : exceptB b = true
    · have h3 := extraSep2 M hc hs hseed b (List.mem_filter.mpr ⟨hb, h2⟩)
      have he : M.run M.start [11,0,15] = M.run M.start [6,14,14,10,11,16,15] :=
        congrArg (fun z => M.step z 15) h
      unfold sep
      rw [he]
      exact h3
    · exact extraSep1 M hc hs hseed b (List.mem_filter.mpr ⟨hb, by simp [h2]⟩)
  · apply size_bound M ([11,0] :: anchors)
    refine List.pairwise_cons.mpr ⟨?_, hp⟩
    intro b hb
    by_cases h2 : b = [6,14,14,10,11,16]
    · subst b
      exact h
    · exact extraSep0 M hc hs hseed b
        (List.mem_filter.mpr ⟨hb, by simp [exceptA, h2]⟩)

#print axioms any_actual196_invariant_needs_42_states

end Fusion196
