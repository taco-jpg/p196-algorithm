import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths30 : List Trace := [
  (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[4,7,9,7], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩]),
  (⟨[8,9,7,0], some 10⟩, [.l ⟨[0], some 10⟩,.f ⟨[8,9,6,9,2], some 0⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩,.f ⟨[16,18,15], some 0⟩,.f ⟨[7,16,15,6], none⟩,.f ⟨[15,13,11,13], none⟩,.f ⟨[6,10,6,6], some 8⟩,.f ⟨[13,0,13,12], some 16⟩,.f ⟨[4,4,4,7,10], none⟩,.f ⟨[8,8,8,15,1], none⟩,.f ⟨[16,16,17,10,3], none⟩,.f ⟨[7,14,15,9,4], some 6⟩,.f ⟨[15,9,11,9,9], some 12⟩,.f ⟨[6,6,2,2,0,3], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.l ⟨[0], some 10⟩,.f ⟨[13,9,10,2,4,13,2], some 0⟩,.f ⟨[4,4,1,3,6,8,6,2], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩])]
theorem ok30 : testRow (⟨[7], some 18⟩ :: firstWords) [8,9,7] [[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths30 = true := by decide +kernel
theorem row30 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [8,9,7] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok30
#print axioms row30

end Fusion196
