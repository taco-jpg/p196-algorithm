import P196.W20ScalarT240.Terminal73ElevenOneCutFifthEquations
import P196.W20ScalarT240.Terminal73ElevenOneCut
import P196.W20ScalarT240.Terminal73ElevenIncomingFifth
import P196.W20ScalarT240.Terminal73MiddleThird
import P196.W20ScalarT240.Terminal77FourFourthClosed

/-! Actual one-cut fifth refinements on the SAME cap rows.
The incoming lower bound and outgoing profile share the actual phase73 word. -/
namespace W20ScalarT240.Terminal73ElevenOneCutFifth
open ColumnNormalization Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_third11_three_eight_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 5≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11)
    (four : (rows.getD (b+73) []).getD 3 0=3 ∨
      (rows.getD (b+73) []).getD 3 0=8) :
    let A := rows.getD (b+73) []
    let B := rows.getD (b+74) []
    let C := rows.getD (b+75) []
    let D := rows.getD (b+76) []
    let s := actualState b A B C D
    FifthProfile (B.getD 4 0) (s 4).hiB (C.getD 4 0) (s 5).hiC (D.getD 4 0) ∧
    (s 5).loB=(s 4).hiB ∧ (s 5).loC=1 ∧
    (A.getD 3 0=3 → 11≤A.getD 4 0 ∧ A.getD 4 0≤18 ∧
      A.getD 4 0≠12 ∧ (s 5).loA=1) ∧
    (A.getD 3 0=8 → 4≤A.getD 4 0 ∧ A.getD 4 0≤8 ∧ (s 5).loA=0) := by
  let A := rows.getD (b+73) []
  let B := rows.getD (b+74) []
  let C := rows.getD (b+75) []
  let D := rows.getD (b+76) []
  let s := actualState b A B C D
  have run : Run b width A B C D s := caps_run width rows hc b hb (by omega)
  have f := Terminal73ElevenBoundary.caps_third11_fourth_profile
    width rows hc b hb hw hz
  have cut := Terminal73ElevenOneCut.caps_third11_three_eight_one_cut
    width rows hc b hb hw hz four
  have late := Terminal77FourFourthClosed.caps_phase76_zero_four_fifth_low_cover
    width rows hc b hb hw cut.2
  have raw := run_three_eight_fifth b width A B C D s run hw four f cut.1 late
  refine ⟨raw.1,raw.2.1,raw.2.2.1,raw.2.2.2.1,?_⟩
  intro y8
  have middle := Terminal73MiddleThird.caps_middle_adjacent
    width rows hc b hb hw (by omega) (by omega)
  have predecessor : (rows.getD (b+72) []).getD 3 0=3 ∨
      (rows.getD (b+72) []).getD 3 0=12 := by
    have adjacent := middle.1
    omega
  have incoming := Terminal73WholeIncoming.caps_run
    width rows hc b hb (by omega)
  have lower := Terminal73ElevenIncomingFifth.incoming_run_eight_fifth_positive
    b width _ _ _ _ incoming hb hw predecessor y8
  have out := raw.2.2.2.2 y8
  have upper : A.getD 4 0≤8 := by omega
  exact ⟨lower,upper,out.2⟩

#print axioms caps_third11_three_eight_fifth
end W20ScalarT240.Terminal73ElevenOneCutFifth
