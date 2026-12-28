import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths36 : List Trace := [
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩,.f ⟨[17,9,9,10], some 2⟩,.f ⟨[8,8,0,1,3], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.l ⟨[4,4], none⟩,.f ⟨[8,8,0,1,5,8], some 8⟩]),
  (⟨[6,14,14,10,11,16,16], some 14⟩, [.r ⟨[16], some 14⟩,.f ⟨[17,9,9,11,14], some 10⟩,.f ⟨[8,8,0,2,7,6], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩,.f ⟨[17,9,9,11], none⟩,.f ⟨[8,8,0,2], some 4⟩])]
theorem ok36 : testRow (⟨[7], some 18⟩ :: firstWords) [8,9,9,15] [[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths36 = true := by decide +kernel
theorem row36 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [8,9,9,15] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok36
#print axioms row36

end Fusion196
