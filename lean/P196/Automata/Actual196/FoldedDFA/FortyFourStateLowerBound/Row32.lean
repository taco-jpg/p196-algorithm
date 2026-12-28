import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths32 : List Trace := [
  (⟨[16,18,14,1], some 0⟩, [.l ⟨[1], some 0⟩,.f ⟨[8,9,6,9,3], some 0⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩,.f ⟨[7,16,14,6], some 2⟩,.f ⟨[15,13,9,13], some 4⟩,.f ⟨[6,10,4,4,8], none⟩,.f ⟨[13,0,9,8,16], none⟩,.f ⟨[4,4,9,17,15], some 14⟩,.f ⟨[8,9,9,15,12], some 10⟩,.f ⟨[17,9,9,11,6], some 2⟩,.f ⟨[8,8,0,2,8,8], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.l ⟨[1], some 0⟩]),
  (⟨[16,18,14,1], some 0⟩, [.l ⟨[1], some 0⟩,.f ⟨[17,9,9,10,3], some 0⟩,.f ⟨[8,8,0,1,4,3], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩,.f ⟨[7,16,14,5], none⟩,.f ⟨[15,13,9,11], none⟩,.f ⟨[6,10,4,2], some 4⟩,.f ⟨[13,0,9,4], some 8⟩,.f ⟨[4,4,9,13,12], none⟩,.f ⟨[8,9,9,7,6], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.l ⟨[1], some 0⟩,.f ⟨[8,8,0,1,2,1], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.l ⟨[1], some 0⟩,.f ⟨[13,9,10,2,4,13,3], some 0⟩,.f ⟨[4,4,1,3,6,8,7,3], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩,.f ⟨[7,16,14], some 10⟩,.f ⟨[15,13,10], some 2⟩,.f ⟨[6,10,5,3], none⟩,.f ⟨[13,0,11,6], none⟩,.f ⟨[4,4,2,8], some 12⟩,.f ⟨[8,8,4,17], some 4⟩,.f ⟨[16,16,9,14], some 10⟩,.f ⟨[7,14,7,5,6], none⟩,.f ⟨[15,8,15,10,12], none⟩,.f ⟨[6,14,14,7,4], some 6⟩,.f ⟨[13,9,9,15,8], some 12⟩,.f ⟨[4,4,0,6,14,11], none⟩,.f ⟨[8,8,0,13,9,4], none⟩,.f ⟨[16,16,1,6,9,9], none⟩,.f ⟨[7,14,8,7,15,18], some 18⟩,.f ⟨[15,8,17,15,11,18], some 18⟩,.f ⟨[6,14,16,14,8,11,18], none⟩,.f ⟨[13,9,14,9,18,3,18], none⟩,.f ⟨[4,4,5,5,9,12,12], some 18⟩,.f ⟨[8,8,10,11,9,5,6], some 18⟩,.f ⟨[16,17,1,3,9,11,13], some 16⟩,.f ⟨[7,15,9,4,13,1,6,11], none⟩,.f ⟨[15,10,9,10,6,3,13,3], none⟩,.f ⟨[6,7,1,1,7,9,7,7], some 6⟩])]
theorem ok32 : testRow (⟨[7], some 18⟩ :: firstWords) [16,18,14] [[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths32 = true := by decide +kernel
theorem row32 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [16,18,14] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok32
#print axioms row32

end Fusion196
