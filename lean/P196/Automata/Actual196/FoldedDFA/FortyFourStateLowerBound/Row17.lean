import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths17 : List Trace := [
  (⟨[2,2,6,14], some 16⟩, [.l ⟨[6,14], some 16⟩,.f ⟨[8,8,13,9], some 14⟩,.f ⟨[16,17,7,0], some 10⟩,.f ⟨[7,15,15,7,1], none⟩,.f ⟨[15,11,11,15,2], none⟩,.f ⟨[6,8,4,8,8], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,4,6], some 4⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[7,0], some 10⟩,.f ⟨[4,4,14,1], some 0⟩,.f ⟨[8,9,8,3], some 0⟩]),
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[14], some 14⟩,.f ⟨[4,5,9], some 10⟩,.f ⟨[8,11,9], some 0⟩,.f ⟨[17,2,9], some 2⟩,.f ⟨[8,10,11,11], none⟩,.f ⟨[17,1,4,4], none⟩,.f ⟨[8,9,5,8], some 8⟩]),
  (⟨[13,0,9,8,12], some 8⟩, [.r ⟨[9,8,12], some 8⟩,.f ⟨[4,4,18,17,4], some 18⟩,.f ⟨[8,9,17,15,10], some 16⟩,.f ⟨[17,9,15,12,2], some 14⟩,.f ⟨[8,8,6,9,5,7], none⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[10], none⟩,.f ⟨[4,5,1], none⟩]),
  (⟨[2,2,6,14], some 16⟩, [.l ⟨[6,14], some 16⟩,.f ⟨[4,4,12,13,9], some 14⟩,.f ⟨[8,9,5,8,0], some 10⟩,.f ⟨[16,18,10,16,1], some 0⟩,.f ⟨[7,16,10,8,8,1], none⟩,.f ⟨[15,13,1,17,16,2], none⟩,.f ⟨[6,10,5,9,15,9], some 4⟩,.f ⟨[13,0,12,9,10,9], some 10⟩,.f ⟨[4,4,3,3,1,1,1], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[9], some 14⟩,.f ⟨[4,5,9], some 8⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩,.f ⟨[4,4,1], some 0⟩]),
  (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[4,7,9,7], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[], some 14⟩,.f ⟨[4,5], some 8⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩,.f ⟨[4,5], some 0⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩]),
  (⟨[2,2,6,14], some 16⟩, [.l ⟨[6,14], some 16⟩,.f ⟨[13,9,10,2,4,13,14,9], some 14⟩,.f ⟨[4,4,1,3,6,8,9,5,5], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩])]
theorem ok17 : testRow (⟨[7], some 18⟩ :: firstWords) [2,2] [[4,4],[6,10],[8,9],[9,16],[10,6],[13,0],[1,7,11],[2,2,6],[4,4,13],[5,10,7],[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths17 = true := by decide +kernel
theorem row17 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[4,4],[6,10],[8,9],[9,16],[10,6],[13,0],[1,7,11],[2,2,6],[4,4,13],[5,10,7],[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [2,2] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok17
#print axioms row17

end Fusion196
