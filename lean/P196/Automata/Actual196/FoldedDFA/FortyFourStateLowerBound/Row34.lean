import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths34 : List Trace := [
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[1], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[1], none⟩,.f ⟨[17,9,9,10,3], none⟩,.f ⟨[8,8,0,1,4], some 6⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩,.f ⟨[15,13,9,13], some 0⟩,.f ⟨[6,10,4,4,4], none⟩,.f ⟨[13,0,9,8,8], none⟩,.f ⟨[4,4,9,17,16], some 16⟩,.f ⟨[8,9,9,15,14], some 14⟩,.f ⟨[17,9,9,11,10], some 10⟩,.f ⟨[8,8,0,2,3,2], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[1], none⟩,.f ⟨[8,8,0,1,2], some 2⟩]),
  (⟨[7,16,14,6,1], none⟩, [.l ⟨[1], none⟩,.f ⟨[13,9,10,2,4,13,3], none⟩,.f ⟨[4,4,1,3,6,8,7], some 6⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩,.f ⟨[15,13,9,13], none⟩,.f ⟨[6,10,4,4], some 8⟩,.f ⟨[13,0,9,8], some 16⟩,.f ⟨[4,4,9,17,15], none⟩,.f ⟨[8,9,9,15,12], none⟩,.f ⟨[17,9,9,11,6], none⟩,.f ⟨[8,8,0,2,8], some 12⟩,.f ⟨[16,16,0,4,17], some 4⟩,.f ⟨[7,14,7,4,12,12], none⟩,.f ⟨[15,8,15,9,5,6], none⟩,.f ⟨[6,14,14,5,15,11], some 12⟩,.f ⟨[13,9,9,12,11,4], some 6⟩,.f ⟨[4,4,0,3,5,6,10], none⟩,.f ⟨[8,8,0,6,10,13,1], none⟩,.f ⟨[16,16,0,13,1,7,3], none⟩,.f ⟨[7,14,7,4,5,8,10], some 6⟩,.f ⟨[15,8,15,8,10,17,0], some 14⟩,.f ⟨[6,14,14,14,9,9,8,5], none⟩,.f ⟨[13,9,10,9,9,9,17,10], none⟩,.f ⟨[4,4,1,1,0,0,8,9], some 2⟩])]
theorem ok34 : testRow (⟨[7], some 18⟩ :: firstWords) [7,16,14,6] [[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths34 = true := by decide +kernel
theorem row34 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [7,16,14,6] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok34
#print axioms row34

end Fusion196
