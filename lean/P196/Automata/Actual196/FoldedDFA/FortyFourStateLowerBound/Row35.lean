import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths35 : List Trace := [
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.l ⟨[], some 10⟩,.f ⟨[13,9,10,2,4,14], some 2⟩,.f ⟨[4,4,1,3,6,9,7], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩])]
theorem ok35 : testRow (⟨[7], some 18⟩ :: firstWords) [8,9,7,0] [[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths35 = true := by decide +kernel
theorem row35 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [8,9,7,0] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok35
#print axioms row35

end Fusion196
