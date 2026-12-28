import P196.W20ScalarT240.Terminal73ElevenEightHighSixth
import P196.W20ScalarT240.Terminal73ElevenEightTightActual
import P196.W20ScalarT240.Terminal73ElevenEightFifthActual
import P196.W20ScalarT240.Terminal76FifthThirteenActual

/-! SAME actual rows join the incoming bound, outgoing profile, and phase76 fifth13 return. -/
namespace W20ScalarT240.Terminal73ElevenEightHighSixth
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

theorem caps_third11_eight_high_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (eight : (rows.getD (base+73) []).getD 4 0=8)
    (high : highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 5=1) :
    (rows.getD (base+73) []).getD 5 0=10 ∧
    highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 6=1 ∧
    (rows.getD (base+74) []).getD 5 0=1 ∧
    highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 5=0 ∧
    (rows.getD (base+75) []).getD 5 0=9 ∧
    highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 6=0 ∧
    (rows.getD (base+76) []).getD 5 0=9 ∧
    highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6=1 ∧
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1 := by
  let A := rows.getD (base+73) []
  let B := rows.getD (base+74) []
  let C := rows.getD (base+75) []
  let D := rows.getD (base+76) []
  let s := actualState base A B C D
  have run : Run base width A B C D s := caps_run width rows hc base hb (by omega)
  have sharp := Terminal73ElevenEightFifth.caps_third11_eight_fifth_sharp
    width rows hc base hb (by omega) hz four
  have selected := fifth_eight_high_selection _ _ _ _ _ _ _ sharp eight high
  have upper : A.getD 5 0+(s 6).hiA≤13 := by
    have tight := Terminal73ElevenEightTightIncoming.caps_third11_eight_small_sixth_tight
      width rows hc base hb hw hz four (by omega) (by omega)
    simpa only [eight] using tight
  have sixth := run_eight_high_sixth_profile base width A B C D s run
    (by omega) eight high sharp upper
  have d5 : D.getD 4 0=13 := selected.2.2.2
  have cut := Terminal73ElevenOneCut.caps_third11_three_eight_one_cut
    width rows hc base hb (by omega) hz (Or.inr four)
  have entry4 : D.take 4=[1,2,0,4] := cut.2
  have lenD : D.length=width := run.2.2.2.2.1
  have entry5 : D.take 5=[1,2,0,4,13] := by
    have h := take_succ_getD D 4 (by omega)
    rw [entry4,d5] at h
    exact h
  have entry6 : D.take 6=[1,2,0,4,13,D.getD 5 0] := by
    have h := take_succ_getD D 5 (by omega)
    rw [entry5] at h
    exact h
  have late := Terminal76FifthThirteen.caps_phase76_120413_candidate_profile
    width rows hc base hb (by omega) (D.getD 5 0) sixth.2 entry6
  have exactSix := high_sixth_nine_selection _ _ _ _ _ _ _ sixth.1 late.1
  exact ⟨exactSix.1,exactSix.2.1,exactSix.2.2.1,exactSix.2.2.2.1,
    exactSix.2.2.2.2.1,exactSix.2.2.2.2.2,late.1,late.2.1,late.2.2⟩

#print axioms caps_third11_eight_high_sixth_profile
end W20ScalarT240.Terminal73ElevenEightHighSixth
