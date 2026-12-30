import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths25 : List Trace := [
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[9], some 14⟩,.f ⟨[4,4,13,9], some 8⟩,.r ⟨[9], some 8⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩,.f ⟨[4,4,12,1], some 0⟩,.f ⟨[8,9,4,3], some 0⟩]),
  (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[4,7,9,7], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩]),
  (⟨[2,2,6,14], some 16⟩, [.l ⟨[14], some 16⟩,.f ⟨[8,9,7,0,10], some 14⟩,.f ⟨[16,18,14,1,1], some 10⟩,.f ⟨[7,16,14,6,2,2], none⟩,.f ⟨[15,13,9,13,4,4], none⟩,.f ⟨[6,10,4,4,8,8], some 8⟩,.f ⟨[13,0,9,8,16,16], some 16⟩,.f ⟨[4,4,9,17,15,14,14], none⟩,.f ⟨[8,9,9,15,12,10,10], none⟩,.f ⟨[17,9,9,11,6,2,2], none⟩,.f ⟨[8,8,0,2,8,8,4], some 4⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩,.f ⟨[4,4,13], some 0⟩,.f ⟨[8,9,6], some 2⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩]),
  (⟨[2,2,6,14], some 16⟩, [.l ⟨[14], some 16⟩,.f ⟨[13,9,10,2,4,14,10], some 14⟩,.f ⟨[4,4,1,3,6,9,6,6], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩])]
theorem ok25 : testRow (⟨[7], some 18⟩ :: firstWords) [2,2,6] [[4,4,13],[5,10,7],[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths25 = true := by decide +kernel
theorem row25 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[4,4,13],[5,10,7],[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [2,2,6] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok25
#print axioms row25

end Fusion196
