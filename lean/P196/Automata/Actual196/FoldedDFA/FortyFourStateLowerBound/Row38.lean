import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths38 : List Trace := [
  (⟨[6,14,14,10,11,16,16], some 14⟩, [.r ⟨[16], some 14⟩,.f ⟨[8,8,0,1,8,12], none⟩,.f ⟨[16,16,0,2,17,5], none⟩,.f ⟨[7,14,7,2,10,13], some 10⟩,.f ⟨[15,8,15,5,1,8], some 2⟩,.f ⟨[6,14,14,11,6,9,10], none⟩,.f ⟨[13,9,10,3,14,9,1], none⟩,.f ⟨[4,4,1,4,8,4,11], some 2⟩,.f ⟨[8,8,2,8,16,9,2], some 6⟩,.f ⟨[16,16,4,17,12,9,5], some 12⟩,.f ⟨[7,14,11,12,11,2,15,8], none⟩,.f ⟨[15,9,4,6,3,6,10,17], none⟩,.f ⟨[6,5,14,10,9,9,7,9], some 16⟩,.f ⟨[12,11,9,1,9,9,16,9], some 12⟩,.f ⟨[3,5,1,11,11,9,6,7,3], none⟩,.f ⟨[6,10,3,3,3,9,13,14,6], none⟩,.f ⟨[13,0,7,6,7,9,7,9,13], none⟩,.f ⟨[4,4,7,13,13,16,16,17,3], some 8⟩,.f ⟨[8,8,15,7,8,14,14,15,7], some 16⟩,.f ⟨[16,17,10,15,17,9,10,11,16], some 12⟩,.f ⟨[7,15,9,7,14,8,1,3,9,10], none⟩,.f ⟨[15,10,9,16,8,17,2,7,9,1], none⟩,.f ⟨[6,7,1,7,15,16,10,9,16,10], some 2⟩,.f ⟨[12,14,2,15,11,14,2,0,14,1], some 6⟩,.f ⟨[3,8,7,8,8,7,7,2,5,6,7], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩,.f ⟨[8,8,0,1], some 2⟩])]
theorem ok38 : testRow (⟨[7], some 18⟩ :: firstWords) [17,9,9,10] [[6,14,14,10,11,16],[17,9,9,10,9,8]] paths38 = true := by decide +kernel
theorem row38 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [17,9,9,10] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok38
#print axioms row38

end Fusion196
