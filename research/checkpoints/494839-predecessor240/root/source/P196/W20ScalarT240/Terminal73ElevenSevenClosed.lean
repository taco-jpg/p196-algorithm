import P196.W20ScalarT240.Terminal73ElevenSevenSixth
import P196.W20ScalarT240.Terminal73ElevenEightTightActual
import P196.W20ScalarT240.Terminal73ElevenEightFifthActual
import P196.W20ScalarT240.Terminal73ElevenFiveClosed
import P196.W20ScalarT240.Terminal76FifthTenLowActual

/-! Actual fifth7 exclusion and the remaining fourth8 fifth6or8 cover. -/
namespace W20ScalarT240.Terminal73ElevenSevenClosed
open Terminal73WholeSuffix Terminal73ElevenSevenSixth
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

theorem caps_third11_eight_seven_false
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (seven : (rows.getD (base+73) []).getD 4 0=7) : False := by
  let A := rows.getD (base+73) []
  let B := rows.getD (base+74) []
  let C := rows.getD (base+75) []
  let D := rows.getD (base+76) []
  let s := actualState base A B C D
  have run : Run base width A B C D s := caps_run width rows hc base hb (by omega)
  have sharp := Terminal73ElevenEightFifth.caps_third11_eight_fifth_sharp
    width rows hc base hb (by omega) hz four
  have selected := fifth_seven_selection _ _ _ _ _ _ _ sharp seven
  have upper : A.getD 5 0+(s 6).hiA≤12 := by
    have tight := Terminal73ElevenEightTightIncoming.caps_third11_eight_small_sixth_tight
      width rows hc base hb hw hz four (by omega) (by omega)
    simpa only [seven] using tight
  have sixth := run_seven_sixth_profile base width A B C D s run
    (by omega) seven sharp upper
  have d5 : D.getD 4 0=10 := selected.2.2.2.2
  have cut := Terminal73ElevenOneCut.caps_third11_three_eight_one_cut
    width rows hc base hb (by omega) hz (Or.inr four)
  have entry4 : D.take 4=[1,2,0,4] := cut.2
  have lenD : D.length=width := run.2.2.2.2.1
  have entry5 : D.take 5=[1,2,0,4,10] := by
    have h := take_succ_getD D 4 (by omega)
    rw [entry4,d5] at h
    exact h
  have entry6 : D.take 6=[1,2,0,4,10,D.getD 5 0] := by
    have h := take_succ_getD D 5 (by omega)
    rw [entry5] at h
    exact h
  exact Terminal76FifthTenLow.caps_phase76_120410_below_three_excluded
    width rows hc base hb (by omega) (D.getD 5 0) sixth.2 entry6

theorem caps_third11_eight_fifth_six_or_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8) :
    (rows.getD (base+73) []).getD 4 0=6 ∨
    (rows.getD (base+73) []).getD 4 0=8 := by
  have range := Terminal73ElevenFiveClosed.caps_third11_eight_fifth_six_eight
    width rows hc base hb hw hz four
  have notseven : (rows.getD (base+73) []).getD 4 0≠7 := by
    intro seven
    exact caps_third11_eight_seven_false width rows hc base hb (by omega) hz four seven
  omega

#print axioms caps_third11_eight_seven_false
#print axioms caps_third11_eight_fifth_six_or_eight
end W20ScalarT240.Terminal73ElevenSevenClosed
