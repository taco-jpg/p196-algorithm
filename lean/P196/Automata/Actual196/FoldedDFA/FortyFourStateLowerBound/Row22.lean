import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths22 : List Trace := [
  (⟨[10,6,14], some 14⟩, [.l ⟨[14], some 14⟩,.f ⟨[4,4,5,10], none⟩,.f ⟨[8,8,11,1], none⟩,.f ⟨[16,17,2,3], none⟩,.f ⟨[7,15,10,5], some 6⟩,.f ⟨[15,11,1,11], some 12⟩,.f ⟨[6,8,3,3,5], none⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[10], none⟩,.f ⟨[1,7,7], some 2⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[14], some 14⟩,.f ⟨[4,4,13,9], some 10⟩,.f ⟨[8,9,7,0], some 2⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[9], some 14⟩,.f ⟨[1,7,16,4], none⟩,.f ⟨[2,15,12,9], none⟩,.f ⟨[5,11,6,0], none⟩,.f ⟨[11,2,13,0], none⟩,.f ⟨[2,4,6,4], some 0⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[14], some 14⟩,.f ⟨[11,0,16,9], some 10⟩,.f ⟨[2,2,7,7,1], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[14], some 14⟩,.f ⟨[13,0,10,9], some 10⟩,.f ⟨[4,4,1,1,1], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[14], some 14⟩,.f ⟨[15,13,10,10], some 10⟩,.f ⟨[6,10,5,2,2], none⟩,.f ⟨[13,0,11,4,4], none⟩,.f ⟨[4,4,2,6,8], some 8⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩,.f ⟨[1,7,6,1], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[14], some 14⟩,.f ⟨[6,14,14,11,10], none⟩,.f ⟨[13,9,10,4,2], none⟩,.f ⟨[4,4,1,5,6], some 4⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩,.f ⟨[1,7,7,1], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[], some 14⟩,.f ⟨[1,7,11], none⟩,.f ⟨[2,15,3], none⟩,.f ⟨[5,10,7], none⟩,.f ⟨[11,0,15], none⟩,.f ⟨[2,2,6], some 12⟩,.f ⟨[4,4,13], some 4⟩,.f ⟨[8,9,6], some 10⟩,.f ⟨[16,18,13], some 0⟩,.f ⟨[7,16,13,4], none⟩,.f ⟨[15,13,7,9], none⟩,.f ⟨[6,10,11,16], some 18⟩,.f ⟨[13,1,4,14], some 18⟩,.f ⟨[4,5,5,9,14], none⟩,.f ⟨[8,10,11,9,9], none⟩,.f ⟨[17,1,4,0,0], none⟩,.f ⟨[8,9,5,4,0], some 0⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩,.f ⟨[1,7,7], some 2⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩,.f ⟨[1,7,7], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[14], some 14⟩,.f ⟨[17,9,9,11,10], some 10⟩,.f ⟨[8,8,0,2,3,2], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩,.f ⟨[1,7,6], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩,.f ⟨[1,7,15,17], some 16⟩,.f ⟨[2,15,11,16], some 14⟩,.f ⟨[5,11,4,14], some 10⟩,.f ⟨[11,2,10,9], some 2⟩,.f ⟨[2,4,3,0,12], none⟩,.f ⟨[4,8,6,1,5], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[14], some 14⟩,.f ⟨[13,9,10,2,4,14,10], some 10⟩,.f ⟨[4,4,1,3,6,9,6,2], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩,.f ⟨[1,7], some 12⟩,.f ⟨[2,15], some 4⟩,.f ⟨[5,10], some 10⟩,.f ⟨[11,1], some 2⟩,.f ⟨[2,3,3], none⟩])]
theorem ok22 : testRow (⟨[7], some 18⟩ :: firstWords) [10,6] [[13,0],[1,7,11],[2,2,6],[4,4,13],[5,10,7],[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths22 = true := by decide +kernel
theorem row22 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[13,0],[1,7,11],[2,2,6],[4,4,13],[5,10,7],[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [10,6] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok22
#print axioms row22

end Fusion196
