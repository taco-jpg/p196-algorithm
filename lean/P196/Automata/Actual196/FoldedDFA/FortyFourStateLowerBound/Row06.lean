import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def paths6 : List Trace := [
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[16,14,6,1], none⟩,.f ⟨[13,13,9,13,2], none⟩,.f ⟨[4,8,4,4,6], some 4⟩]),
  (⟨[6,13], none⟩, [.l ⟨[13], none⟩,.f ⟨[17,7], none⟩,.f ⟨[8,15], some 14⟩,.r ⟨[15], some 14⟩,.f ⟨[13,11], some 10⟩,.f ⟨[4,6,3], none⟩]),
  (⟨[6,13], none⟩, [.l ⟨[13], none⟩,.f ⟨[10,3], some 8⟩,.f ⟨[1,4,11], none⟩,.f ⟨[2,9,3], none⟩]),
  (⟨[6,13], none⟩, [.l ⟨[13], none⟩,.f ⟨[1,5], some 8⟩]),
  (⟨[13,7], none⟩, [.r ⟨[7], none⟩]),
  (⟨[15], some 16⟩, [.r ⟨[], some 16⟩,.f ⟨[13], some 12⟩,.f ⟨[4,7], none⟩]),
  (⟨[16,16,0,2,1,17], some 14⟩, [.r ⟨[16,0,2,1,17], some 14⟩,.f ⟨[13,12,1,4,3,15], some 10⟩,.f ⟨[4,7,4,5,7,9,7], none⟩]),
  (⟨[6,13], none⟩, [.l ⟨[13], none⟩,.f ⟨[8,12], some 8⟩,.f ⟨[17,4], some 18⟩,.r ⟨[4], some 18⟩,.f ⟨[12,9], some 16⟩,.f ⟨[3,3,7], none⟩]),
  (⟨[18,7], some 0⟩, [.r ⟨[7], some 0⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[11,10], none⟩,.f ⟨[13,3,2], none⟩,.f ⟨[4,7,5], some 4⟩]),
  (⟨[6,13], none⟩, [.l ⟨[13], none⟩,.f ⟨[4,5,7], none⟩]),
  (⟨[6,13], none⟩, [.l ⟨[13], none⟩,.f ⟨[8,9,7], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,4,6], some 4⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[7,0], some 10⟩,.f ⟨[12,14,1], some 0⟩,.f ⟨[3,8,6,1], none⟩]),
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[14], some 14⟩,.f ⟨[13,9], some 10⟩,.f ⟨[4,4,1], none⟩]),
  (⟨[6,13], none⟩, [.l ⟨[13], none⟩,.f ⟨[4,4,4], some 8⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[10], none⟩,.f ⟨[13,1], none⟩,.f ⟨[4,5], some 2⟩]),
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[14], some 16⟩,.f ⟨[13,9], some 14⟩,.f ⟨[4,4,5], none⟩]),
  (⟨[6,13], none⟩, [.l ⟨[13], none⟩,.f ⟨[8,9,7,8], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩,.f ⟨[12,1], some 0⟩,.f ⟨[3,4,1], none⟩]),
  (⟨[15,8,15,4,7,9,7], none⟩, [.r ⟨[4,7,9,7], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩]),
  (⟨[6,13], none⟩, [.l ⟨[13], none⟩,.f ⟨[8,9,7,0,8], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩,.f ⟨[13], some 0⟩,.f ⟨[4,4], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[9,8], none⟩]),
  (⟨[6,14,14,10,11,16,16], some 14⟩, [.r ⟨[16], some 14⟩,.f ⟨[13,13], some 10⟩,.f ⟨[4,8,5], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩])]
theorem ok6 : testRow (⟨[7], some 18⟩ :: firstWords) [6] [[7],[8],[9],[10],[13],[15],[16],[17],[18],[1,7],[2,2],[4,4],[6,10],[8,9],[9,16],[10,6],[13,0],[1,7,11],[2,2,6],[4,4,13],[5,10,7],[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] paths6 = true := by decide +kernel
theorem row6 {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ b ∈ ([[7],[8],[9],[10],[13],[15],[16],[17],[18],[1,7],[2,2],[4,4],[6,10],[8,9],[9,16],[10,6],[13,0],[1,7,11],[2,2,6],[4,4,13],[5,10,7],[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]] : List P), sep M [6] b :=
  row_sound M hc hs _ (initial_accept M hc hseed) _ _ _ ok6
#print axioms row6

end Fusion196
