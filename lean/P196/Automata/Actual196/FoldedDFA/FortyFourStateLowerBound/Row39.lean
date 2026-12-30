import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths39 : List Trace := [
  (⟨[6,14,14,10,11,16,16], some 14⟩, [.l ⟨[16], some 14⟩,.f ⟨[8,8,0,1,0,18,15,12], none⟩,.f ⟨[16,16,0,2,1,17,12,6], none⟩,.f ⟨[7,14,7,2,3,9,11,9], some 12⟩,.f ⟨[15,8,15,4,7,9,3,0], some 6⟩,.f ⟨[6,14,14,10,11,16,12,3,6], none⟩,.l ⟨[12,3,6], none⟩,.f ⟨[8,8,0,1,0,18,11,6,9], some 12⟩,.f ⟨[16,16,0,2,1,17,3,14,9], some 4⟩,.f ⟨[7,14,7,2,3,9,11,8,4,14], none⟩,.f ⟨[15,8,15,4,7,9,2,17,9,9], none⟩,.f ⟨[6,14,14,10,11,16,11,10,8,0], some 0⟩,.f ⟨[13,9,10,2,4,14,4,1,17,0], some 0⟩,.f ⟨[4,4,1,3,6,9,9,5,9,8,0], none⟩])]
theorem ok39 : testRow (⟨[7], some 18⟩ :: firstWords) [6,14,14,10,11,16] [[17,9,9,10,9,8]] paths39 = true := by decide +kernel
theorem row39 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[17,9,9,10,9,8]] : List P), sep M [6,14,14,10,11,16] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok39
#print axioms row39

end Fusion196
