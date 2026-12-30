import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths33 : List Trace := [
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩,.f ⟨[8,9,6,9,3], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩,.f ⟨[8,9,7,0], some 2⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩,.f ⟨[8,9,6,9,9,8], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩,.f ⟨[8,9,6,9], some 2⟩]),
  (⟨[4,4,13,9], some 14⟩, [.l ⟨[], some 14⟩,.f ⟨[8,8,0,1,6], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.l ⟨[], some 14⟩,.f ⟨[13,9,10,2,4,14], some 10⟩,.f ⟨[4,4,1,3,6,9,6], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩,.f ⟨[8,9,7,0], none⟩])]
theorem ok33 : testRow (⟨[7], some 18⟩ :: firstWords) [4,4,13,9] [[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths33 = true := by decide +kernel
theorem row33 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [4,4,13,9] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok33
#print axioms row33

end Fusion196
