import P196.W20ScalarT240.Terminal73ElevenEightFourIncoming
import P196.W20ScalarT240.Terminal73ElevenEightFourOutgoing

/-! The SAME phase73 word cannot satisfy the incoming and outgoing (8,4) arms. -/
namespace W20ScalarT240.Terminal73ElevenEightFourClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem joined_runs_eight_four_impossible
    (base width : Nat) (U V A B C D : List Nat)
    (si : Nat → Terminal73WholeIncoming.State)
    (so : Nat → Terminal73WholeSuffix.State)
    (hin : Terminal73WholeIncoming.Run base width U V A si)
    (hout : Terminal73WholeSuffix.Run base width A B C D so)
    (hw : 7≤width)
    (predecessor : V.getD 3 0=3 ∨ V.getD 3 0=12)
    (four : A.getD 3 0=8) (five : A.getD 4 0=4)
    (fp : Terminal73ElevenOneCutFifth.FifthProfile
      (B.getD 4 0) (so 4).hiB (C.getD 4 0) (so 5).hiC (D.getD 4 0)) :
    False := by
  have selected := Terminal73ElevenEightFourOutgoing.run_eight_four_selection
    base width A B C D so hout (by omega) four five fp
  have upper := Terminal73ElevenEightFourOutgoing.run_eight_four_sixth_upper
    base width A B C D so hout (by omega) five selected.1 selected.2.1 selected.2.2
  have lower := Terminal73ElevenEightFourIncoming.incoming_run_eight_four_sixth_lower
    base width U V A si hin hw predecessor four five
  omega

#print axioms joined_runs_eight_four_impossible
end W20ScalarT240.Terminal73ElevenEightFourClosed
