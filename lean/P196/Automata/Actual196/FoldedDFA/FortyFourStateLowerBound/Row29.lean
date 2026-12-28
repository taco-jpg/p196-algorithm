import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths29 : List Trace := [
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[6,1], none⟩]),
  (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[4,7,9,7], none⟩,.f ⟨[15,13,9,9,14,18,14], none⟩,.f ⟨[6,10,4,0,5,14,14], some 10⟩,.f ⟨[13,0,9,0,11,9,10], some 2⟩,.f ⟨[4,4,9,9,2,2,1,3], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[6,1], none⟩,.f ⟨[7,16,14,11,7], some 2⟩,.f ⟨[15,13,10,3,15], some 4⟩,.f ⟨[6,10,5,4,9,10], none⟩,.f ⟨[13,0,11,9,9,1], none⟩,.f ⟨[4,4,2,1,9,11], some 2⟩,.f ⟨[8,8,4,3,9,2], some 6⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[], some 14⟩,.f ⟨[15,13,10], some 10⟩,.f ⟨[6,10,5,2], none⟩,.f ⟨[13,0,11,4], none⟩,.f ⟨[4,4,2,6], some 8⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩,.f ⟨[15,13,9,3], none⟩,.f ⟨[6,10,3,13], some 6⟩,.f ⟨[13,0,8,6], some 14⟩,.f ⟨[4,4,8,14,11], none⟩,.f ⟨[8,8,17,9,4], none⟩,.f ⟨[16,17,14,9,9], none⟩,.f ⟨[7,15,13,5,0], some 0⟩,.f ⟨[15,11,7,11,0], some 0⟩,.f ⟨[6,8,9,9,2,0], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[6,1], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[6,1], none⟩,.f ⟨[17,9,9,10,13,2], none⟩,.f ⟨[8,8,0,1,5,6], some 4⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[6,1], none⟩,.f ⟨[7,16,14,6,7,7], some 2⟩,.f ⟨[15,13,9,13,14,14], some 4⟩,.f ⟨[6,10,4,4,9,10,9], none⟩,.f ⟨[13,0,9,9,9,1,0], none⟩,.f ⟨[4,4,9,18,18,10,1], some 0⟩,.f ⟨[8,9,9,17,18,1,3], some 0⟩,.f ⟨[17,9,9,15,17,3,6], some 0⟩,.f ⟨[8,8,0,6,14,11,9,6], none⟩,.f ⟨[16,16,0,13,9,3,9,13], none⟩,.f ⟨[7,14,7,4,3,13,13,3], some 8⟩,.f ⟨[15,8,15,8,7,7,7,7], some 16⟩,.f ⟨[6,14,14,14,15,14,14,14,14], none⟩,.f ⟨[13,9,10,10,12,10,10,10,10], none⟩,.f ⟨[4,4,1,2,4,4,2,2,2], some 2⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[6,1], none⟩,.f ⟨[8,8,0,1,7,7], some 2⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[6,1], none⟩,.f ⟨[13,9,10,2,4,13,13,2], none⟩,.f ⟨[4,4,1,3,6,8,8,6], some 4⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩,.f ⟨[15,13,10], none⟩,.f ⟨[6,10,5], some 2⟩,.f ⟨[13,0,11], some 4⟩,.f ⟨[4,4,2,6], none⟩])]
theorem ok29 : testRow (⟨[7], some 18⟩ :: firstWords) [7,16,14] [[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths29 = true := by decide +kernel
theorem row29 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [7,16,14] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok29
#print axioms row29

end Fusion196
