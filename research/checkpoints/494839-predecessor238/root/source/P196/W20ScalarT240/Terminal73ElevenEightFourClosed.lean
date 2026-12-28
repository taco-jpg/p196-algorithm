import P196.W20ScalarT240.Terminal73ElevenEightFourContradiction
import P196.W20ScalarT240.Terminal73ElevenOneCutFifthActual
import P196.W20ScalarT240.Terminal73ElevenFifthClosed

/-! Actual exclusion of fourth8/fifth4 and the resulting uniform fifth interval.
The incoming and outgoing traces are both extracted from the SAME rows. -/
namespace W20ScalarT240.Terminal73ElevenEightFourClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_third11_eight_four_false
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 7≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11)
    (four : (rows.getD (b+73) []).getD 3 0=8)
    (five : (rows.getD (b+73) []).getD 4 0=4) : False := by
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
  have fifth := Terminal73ElevenOneCutFifth.caps_third11_three_eight_fifth
    width rows hc b hb (by omega) hz (Or.inr four)
  have middle := Terminal73MiddleThird.caps_middle_adjacent
    width rows hc b hb (by omega) (by omega) (by omega)
  have predecessor : V.getD 3 0=3 ∨ V.getD 3 0=12 := by
    have adjacent := middle.1
    change V.getD 3 0+8=A.getD 2 0 ∨ V.getD 3 0=A.getD 2 0+1 at adjacent
    have z : A.getD 2 0=11 := hz
    omega
  exact joined_runs_eight_four_impossible b width U V A B C D si so
    hin hout hw predecessor four five fifth.1

theorem caps_third11_fifth_five_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 7≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11) :
    5≤(rows.getD (b+73) []).getD 4 0 ∧
    (rows.getD (b+73) []).getD 4 0≤9 ∧
    (Terminal73WholeSuffix.actualState b
      (rows.getD (b+73) []) (rows.getD (b+74) [])
      (rows.getD (b+75) []) (rows.getD (b+76) []) 5).loA=0 := by
  have refined := Terminal73ElevenFifthClosed.caps_third11_fifth_reduced
    width rows hc b hb (by omega) hz
  have small := Terminal73ElevenFifthClosed.caps_third11_fifth_small
    width rows hc b hb (by omega) hz
  have notfour : (rows.getD (b+73) []).getD 4 0≠4 := by
    intro five
    have p := refined.1
    unfold Terminal73ElevenFifthClosed.SurvivingFifthProfile at p
    have four : (rows.getD (b+73) []).getD 3 0=8 := by omega
    exact caps_third11_eight_four_false width rows hc b hb hw hz four five
  have lower : 5≤(rows.getD (b+73) []).getD 4 0 := by
    have lo := small.1
    omega
  exact ⟨lower,small.2.1,small.2.2⟩

#print axioms caps_third11_eight_four_false
#print axioms caps_third11_fifth_five_nine
end W20ScalarT240.Terminal73ElevenEightFourClosed
