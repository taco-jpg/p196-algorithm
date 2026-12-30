import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths27 : List Trace := [
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩,.f ⟨[11,0,15,8,12], some 8⟩,.f ⟨[2,2,6,14,11,11], none⟩,.f ⟨[4,4,13,9,4,4], none⟩,.f ⟨[8,9,6,9,9,8], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩,.f ⟨[11,0,15,12,2], none⟩,.f ⟨[2,2,6,9,5], some 4⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[4], none⟩,.f ⟨[6,14,14,10], some 8⟩,.f ⟨[13,9,10,1], some 18⟩,.f ⟨[4,4,1,2,10], none⟩,.f ⟨[8,8,2,5,1], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩,.f ⟨[11,0,15,2], some 0⟩,.f ⟨[2,2,6,8,2], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[4], none⟩,.f ⟨[8,9,6,9,9], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩,.f ⟨[11,0,15,2], none⟩,.f ⟨[2,2,6,8], some 4⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[4], none⟩,.f ⟨[17,9,9,10,9], none⟩,.f ⟨[8,8,0,1,1], some 0⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩,.f ⟨[11,0,15], some 0⟩,.f ⟨[2,2,6,6], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[4], none⟩,.f ⟨[8,8,0,1,5], some 8⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[4], none⟩,.f ⟨[13,9,10,2,4,13,9], none⟩,.f ⟨[4,4,1,3,6,8,4], some 0⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩,.f ⟨[11,0,15], none⟩,.f ⟨[2,2,6], some 12⟩,.f ⟨[4,4,13], some 4⟩,.f ⟨[8,9,6], some 10⟩,.f ⟨[16,18,13], some 0⟩,.f ⟨[7,16,13,4], none⟩,.f ⟨[15,13,7,9], none⟩,.f ⟨[6,10,11,16], some 18⟩,.f ⟨[13,1,4,14], some 18⟩,.f ⟨[4,5,5,9,14], none⟩,.f ⟨[8,10,11,9,9], none⟩,.f ⟨[17,1,4,0,0], none⟩,.f ⟨[8,9,5,4,0], some 0⟩])]
theorem ok27 : testRow (⟨[7], some 18⟩ :: firstWords) [5,10,7] [[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths27 = true := by decide +kernel
theorem row27 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [5,10,7] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok27
#print axioms row27

end Fusion196
