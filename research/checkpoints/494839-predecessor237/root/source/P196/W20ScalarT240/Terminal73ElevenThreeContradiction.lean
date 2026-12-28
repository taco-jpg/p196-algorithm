import P196.W20ScalarT240.Terminal73ElevenOneCutFifthEquations
import P196.W20ScalarT240.Terminal73ElevenThreeIncoming

/-! The two traces share the identical phase73 word A. -/
namespace W20ScalarT240.Terminal73ElevenThreeClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem joined_runs_three_impossible
    (base width : Nat) (U V A B C D : List Nat)
    (si : Nat → Terminal73WholeIncoming.State)
    (so : Nat → Terminal73WholeSuffix.State)
    (hin : Terminal73WholeIncoming.Run base width U V A si)
    (hout : Terminal73WholeSuffix.Run base width A B C D so)
    (hw : 6≤width) (predecessor : V.getD 3 0=3 ∨ V.getD 3 0=12)
    (four : A.getD 3 0=3)
    (fp : Terminal73ElevenBoundary.FourthProfile (A.getD 3 0) (so 4).hiA
      (B.getD 3 0) (so 3).hiB (so 4).hiB (C.getD 3 0) (so 4).hiC (D.getD 3 0))
    (hcut : (so 4).hiC=1)
    (late : D.getD 4 0=1 ∨ D.getD 4 0=2 ∨ D.getD 4 0=3 ∨
      D.getD 4 0=4 ∨ D.getD 4 0=10 ∨ D.getD 4 0=11 ∨
      D.getD 4 0=12 ∨ D.getD 4 0=13) : False := by
  have out := Terminal73ElevenOneCutFifth.run_three_eight_fifth
    base width A B C D so hout (by omega) (Or.inl four) fp hcut late
  have lower : 11≤A.getD 4 0 := (out.2.2.2.1 four).1
  have upper := Terminal73ElevenThreeIncoming.incoming_run_three_fifth_upper
    base width U V A si hin hw predecessor four
  omega

#print axioms joined_runs_three_impossible
end W20ScalarT240.Terminal73ElevenThreeClosed
