import P196.W20ScalarT240.Terminal73ElevenThreeContradiction
import P196.W20ScalarT240.Terminal73ElevenOneCut
import P196.W20ScalarT240.Terminal73MiddleThird
import P196.W20ScalarT240.Terminal77FourFourthClosed

/-! The fourth3 branch of actual third11 contradicts its incoming word. -/
namespace W20ScalarT240.Terminal73ElevenThreeClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_third11_fourth_three_false
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 6≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11)
    (four : (rows.getD (b+73) []).getD 3 0=3) : False := by
  let U := rows.getD (b+71) []
  let V := rows.getD (b+72) []
  let A := rows.getD (b+73) []
  let B := rows.getD (b+74) []
  let C := rows.getD (b+75) []
  let D := rows.getD (b+76) []
  let si := Terminal73WholeIncoming.actualState b U V A
  let so := Terminal73WholeSuffix.actualState b A B C D
  have hin : Terminal73WholeIncoming.Run b width U V A si :=
    Terminal73WholeIncoming.caps_run width rows hc b hb (by omega)
  have hout : Terminal73WholeSuffix.Run b width A B C D so :=
    Terminal73WholeSuffix.caps_run width rows hc b hb (by omega)
  have fp := Terminal73ElevenBoundary.caps_third11_fourth_profile
    width rows hc b hb (by omega) hz
  have cut := Terminal73ElevenOneCut.caps_third11_three_eight_one_cut
    width rows hc b hb (by omega) hz (Or.inl four)
  have late := Terminal77FourFourthClosed.caps_phase76_zero_four_fifth_low_cover
    width rows hc b hb (by omega) cut.2
  have middle := Terminal73MiddleThird.caps_middle_adjacent
    width rows hc b hb (by omega) (by omega) (by omega)
  have predecessor : V.getD 3 0=3 ∨ V.getD 3 0=12 := by
    have adjacent := middle.1
    change V.getD 3 0+8=A.getD 2 0 ∨ V.getD 3 0=A.getD 2 0+1 at adjacent
    have z : A.getD 2 0=11 := hz
    omega
  exact joined_runs_three_impossible b width U V A B C D si so
    hin hout hw predecessor four fp cut.1 late

theorem caps_third11_fourth_reduced
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 6≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11) :
    (rows.getD (b+73) []).getD 3 0=4 ∨
    (rows.getD (b+73) []).getD 3 0=8 ∨
    (rows.getD (b+73) []).getD 3 0=9 := by
  have fp := Terminal73ElevenBoundary.caps_third11_fourth_profile
    width rows hc b hb (by omega) hz
  unfold Terminal73ElevenBoundary.FourthProfile at fp
  rcases fp with p3 | p8 | p49
  · exact False.elim (caps_third11_fourth_three_false width rows hc b hb hw hz p3.1)
  · exact Or.inr (Or.inl p8.1)
  · rcases p49.1 with p4 | p9
    · exact Or.inl p4
    · exact Or.inr (Or.inr p9)

#print axioms caps_third11_fourth_three_false
#print axioms caps_third11_fourth_reduced
end W20ScalarT240.Terminal73ElevenThreeClosed
