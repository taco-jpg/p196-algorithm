import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths37 : List Trace := [
  (⟨[16,18,14,1], some 0⟩, [.l ⟨[], some 0⟩,.f ⟨[8,8,0,1,1], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.l ⟨[], some 0⟩,.f ⟨[13,9,10,2,4,13], some 2⟩,.f ⟨[4,4,1,3,6,8,6], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩,.f ⟨[7,16,14,6], some 2⟩,.f ⟨[15,13,9,13], some 4⟩,.f ⟨[6,10,4,4,8], none⟩,.f ⟨[13,0,9,8,16], none⟩,.f ⟨[4,4,9,17,15], some 14⟩,.f ⟨[8,9,9,15,12], some 10⟩,.f ⟨[17,9,9,11,6], some 2⟩,.f ⟨[8,8,0,2,8,8], none⟩])]
theorem ok37 : testRow (⟨[7], some 18⟩ :: firstWords) [16,18,14,1] [[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths37 = true := by decide +kernel
theorem row37 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [16,18,14,1] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok37
#print axioms row37

end Fusion196
