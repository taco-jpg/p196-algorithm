import P196.W20ScalarT240.Terminal73ElevenSixZeroSeventh
import P196.W20ScalarT240.Terminal73ElevenSixSevenIncoming
import P196.W20ScalarT240.Terminal73ElevenSixActual
import P196.W20ScalarT240.Terminal73MiddleThird
import P196.W20ScalarT240.Terminal76FifthFourZeroActual

/-! Same actual incoming, outgoing, and late-return rows above D76 sixth0. -/
namespace W20ScalarT240.Terminal73ElevenSixZeroSeventh
open ColumnNormalization Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n++[q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons x q ih =>
      cases n with
      | zero => rfl
      | succ n =>
          have hn' : n<q.length := by
            simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn
          change x :: q.take (n+1)=x :: (q.take n++[q.getD n 0])
          exact congrArg (List.cons x) (ih n hn')

theorem caps_third11_eight_six_zero_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (six : (rows.getD (base+73) []).getD 4 0=6)
    (dZero : (rows.getD (base+76) []).getD 5 0=0) :
    (rows.getD (base+76) []).getD 4 0=4 ∧
    ZeroSeventhProfile
      ((rows.getD (base+73) []).getD 5 0)
      ((rows.getD (base+73) []).getD 6 0)
      (highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 7)
      ((rows.getD (base+74) []).getD 6 0)
      (highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 6)
      ((rows.getD (base+75) []).getD 6 0)
      (highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 7)
      ((rows.getD (base+76) []).getD 6 0) ∧
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1 := by
  let U := rows.getD (base+71) []
  let V := rows.getD (base+72) []
  let A := rows.getD (base+73) []
  let B := rows.getD (base+74) []
  let C := rows.getD (base+75) []
  let D := rows.getD (base+76) []
  let si := Terminal73WholeIncoming.actualState base U V A
  let s := actualState base A B C D
  have incoming : Terminal73WholeIncoming.Run base width U V A si :=
    Terminal73WholeIncoming.caps_run width rows hc base hb (by omega)
  have outgoing : Run base width A B C D s := caps_run width rows hc base hb (by omega)
  have middle := Terminal73MiddleThird.incoming_run_middle_adjacent
    base width U V A si incoming (by omega) (by omega) (by omega)
  have predecessor : V.getD 3 0=3 ∨ V.getD 3 0=12 := by
    have h := middle.1
    have z : A.getD 2 0=11 := hz
    omega
  have incomingUpper : A.getD 5 0=7 → A.getD 6 0≤16 := by
    intro seven
    exact Terminal73ElevenSixSevenIncoming.incoming_run_six_seven_seventh_upper
      base width U V A si incoming hw predecessor four six seven
  have sharp := Terminal73ElevenEightFifth.caps_third11_eight_fifth_sharp
    width rows hc base hb (by omega) hz four
  have fifth := Terminal73ElevenSixSixth.fifth_six_selection _ _ _ _ _ _ _ sharp six
  have bounds := outgoing.2.2.2.2.2.2.2.2.2.1
  have bd5 := bounds 5 (by omega)
  have dh : D.getD 4 0=3 ∨ D.getD 4 0=4 := by
    have h := fifth.2.2.2
    have wb := bd5.2.2.2.2.2.1
    omega
  have cut := Terminal73ElevenOneCut.caps_third11_three_eight_one_cut
    width rows hc base hb (by omega) hz (Or.inr four)
  have entry4 : D.take 4=[1,2,0,4] := cut.2
  have lenD : D.length=width := outgoing.2.2.2.2.1
  have entry5 : D.take 5=[1,2,0,4,D.getD 4 0] := by
    have h := take_succ_getD D 4 (by omega)
    rw [entry4] at h
    exact h
  have entry6 : D.take 6=[1,2,0,4,D.getD 4 0,0] := by
    have h := take_succ_getD D 5 (by omega)
    rw [entry5,dZero] at h
    exact h
  have threeFour := Terminal76ThreeFourSixth.caps_phase76_1204_three_four_sixth_cover
    width rows hc base hb (by omega) (D.getD 4 0) 0 dh entry6
  have dFour : D.getD 4 0=4 := by
    rcases dh with h3 | h4
    · have bad := threeFour.1 h3
      omega
    · exact h4
  have entry : D.take 6=[1,2,0,4,4,0] := by simpa only [dFour] using entry6
  have late := Terminal76FifthFourZero.caps_phase76_120440_next
    width rows hc base hb (by omega) entry
  have profile := run_six_zero_seventh_profile base width A B C D s outgoing
    (by omega) six sharp dFour dZero incomingUpper late.1
  exact ⟨dFour,profile,late.2⟩

#print axioms caps_third11_eight_six_zero_seventh_profile
end W20ScalarT240.Terminal73ElevenSixZeroSeventh
