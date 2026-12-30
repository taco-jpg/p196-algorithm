import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths16 : List Trace := [
  (⟨[1,7,11,10], none⟩, [.l ⟨[11,10], none⟩,.f ⟨[4,5,3,2], none⟩]),
  (⟨[1,7,11,10], none⟩, [.l ⟨[11,10], none⟩,.f ⟨[8,9,3,2], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,4,6], some 4⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[7,0], some 10⟩,.f ⟨[2,14,14,1], some 0⟩,.f ⟨[5,9,9,3], some 0⟩]),
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩]),
  (⟨[1,7,11,10], none⟩, [.l ⟨[11,10], none⟩,.f ⟨[1,7,8,3], some 2⟩]),
  (⟨[1,7,11,10], none⟩, [.l ⟨[11,10], none⟩,.f ⟨[4,4,2,3], some 2⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[10], none⟩,.f ⟨[2,15,1], none⟩,.f ⟨[5,10,3], none⟩,.f ⟨[11,0,7], none⟩,.f ⟨[2,2,7], some 14⟩,.f ⟨[4,4,15], some 8⟩,.f ⟨[8,9,10], some 18⟩,.f ⟨[17,9,1], some 18⟩,.f ⟨[8,7,11,10], none⟩,.f ⟨[16,15,3,2], none⟩,.f ⟨[7,13,9,5], some 4⟩,.f ⟨[15,6,9,11], some 8⟩,.f ⟨[6,12,16,1,10], none⟩,.f ⟨[13,5,13,4,1], none⟩,.f ⟨[4,9,9,8,5], some 2⟩]),
  (⟨[1,7,11,10], none⟩, [.l ⟨[11,10], none⟩,.f ⟨[4,4,13,3,2], none⟩,.f ⟨[8,9,6,7,4], none⟩]),
  (⟨[1,7,11,10], none⟩, [.l ⟨[11,10], none⟩,.f ⟨[8,9,7,4,2], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩,.f ⟨[2,14,1], some 0⟩,.f ⟨[5,8,3], some 0⟩]),
  (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[4,7,9,7], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩]),
  (⟨[1,7,11,10], none⟩, [.l ⟨[11,10], none⟩,.f ⟨[8,9,7,0,4,2], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩,.f ⟨[2,15], some 0⟩,.f ⟨[5,10], some 2⟩,.f ⟨[11,0], some 6⟩,.f ⟨[2,2,6], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩]),
  (⟨[1,7,11,10], none⟩, [.l ⟨[11,10], none⟩,.f ⟨[13,9,10,2,4,14,4,2], none⟩,.f ⟨[4,4,1,3,6,9,9,6], some 4⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩])]
theorem ok16 : testRow (⟨[7], some 18⟩ :: firstWords) [1,7] [[2,2],[4,4],[6,10],[8,9],[9,16],[10,6],[13,0],[1,7,11],[2,2,6],[4,4,13],[5,10,7],[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths16 = true := by decide +kernel
theorem row16 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[2,2],[4,4],[6,10],[8,9],[9,16],[10,6],[13,0],[1,7,11],[2,2,6],[4,4,13],[5,10,7],[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [1,7] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok16
#print axioms row16

end Fusion196
