import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Fusion

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def firstWords : List Word := [⟨[15], some 16⟩,⟨[6,13], none⟩,⟨[13,7], none⟩,⟨[4,11], some 14⟩,⟨[9,3], some 10⟩,⟨[18,7], some 0⟩,⟨[9,16,7], none⟩,⟨[10,6,14], some 14⟩,⟨[1,7,11,10], none⟩,⟨[2,15,3,2], none⟩,⟨[5,10,7,4], none⟩,⟨[11,0,15,8], none⟩,⟨[2,2,6,14], some 16⟩,⟨[4,4,13,9], some 14⟩,⟨[8,9,7,0], some 10⟩,⟨[16,18,14,1], some 0⟩,⟨[7,16,14,6,1], none⟩,⟨[15,13,9,13,2], none⟩,⟨[6,10,4,4,6], some 4⟩,⟨[13,0,9,8,12], some 8⟩,⟨[4,4,9,17,11,11], none⟩,⟨[8,9,9,15,4,4], none⟩,⟨[17,9,9,10,9,8], none⟩,⟨[8,8,0,1,0,18], some 16⟩,⟨[16,16,0,2,1,17], some 14⟩,⟨[7,14,7,2,3,9,13], none⟩,⟨[15,8,15,4,7,9,7], none⟩,⟨[6,14,14,10,11,16,16], some 14⟩,⟨[13,9,10,2,4,14,14], some 10⟩,⟨[4,4,1,3,6,9,10,6], none⟩,⟨[8,8,2,6,13,9,0,13], none⟩,⟨[16,16,4,13,6,9,2,7], none⟩,⟨[7,14,11,8,10,15,11,9], some 14⟩,⟨[15,9,3,18,1,12,4,0], some 10⟩,⟨[6,5,13,12,10,4,7,4,1], none⟩,⟨[12,11,7,6,1,9,14,8,2], none⟩,⟨[3,5,9,13,7,11,4,13,10], some 4⟩,⟨[6,11,9,6,16,2,10,7,1], some 10⟩,⟨[13,2,9,14,12,6,0,15,3], some 0⟩,⟨[4,6,12,4,8,9,6,6,9,3], none⟩,⟨[8,13,4,9,16,18,12,12,18,6], none⟩]
theorem initial_check : checkForwardChain ⟨[7], some 18⟩ firstWords = true := by decide +kernel
theorem initial_accept {N : Nat} (M : DFA N) (hc : Closed M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ w ∈ (⟨[7], some 18⟩ : Word) :: firstWords, M.accepts w :=
  forwardChain_accepted M hc _ _ initial_check hseed
#print axioms initial_accept

end Fusion196
