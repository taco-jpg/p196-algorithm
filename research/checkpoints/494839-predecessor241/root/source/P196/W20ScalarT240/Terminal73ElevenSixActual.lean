import P196.W20ScalarT240.Terminal73ElevenSixSixth
import P196.W20ScalarT240.Terminal73ElevenEightFifthActual
import P196.W20ScalarT240.Terminal76ThreeFourSixth

/-! Actual fifth6 sixth pruning from the same phase76 three/four return cover. -/
namespace W20ScalarT240.Terminal73ElevenSixSixth
open Terminal73WholeSuffix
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

theorem caps_third11_eight_six_sixth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (six : (rows.getD (base+73) []).getD 4 0=6) :
    SixthValues ((rows.getD (base+73) []).getD 5 0) := by
  let A := rows.getD (base+73) []
  let B := rows.getD (base+74) []
  let C := rows.getD (base+75) []
  let D := rows.getD (base+76) []
  let s := actualState base A B C D
  have run : Run base width A B C D s := caps_run width rows hc base hb (by omega)
  have sharp := Terminal73ElevenEightFifth.caps_third11_eight_fifth_sharp
    width rows hc base hb (by omega) hz four
  have sel := fifth_six_selection _ _ _ _ _ _ _ sharp six
  have bounds := run.2.2.2.2.2.2.2.2.2.1
  have bound5 := bounds 5 (by omega)
  have dh : D.getD 4 0=3 ∨ D.getD 4 0=4 := by
    have e := sel.2.2.2
    have wb := bound5.2.2.2.2.2.1
    omega
  have cut := Terminal73ElevenOneCut.caps_third11_three_eight_one_cut
    width rows hc base hb (by omega) hz (Or.inr four)
  have entry4 : D.take 4=[1,2,0,4] := cut.2
  have lenD : D.length=width := run.2.2.2.2.1

  have entry5 : D.take 5=[1,2,0,4,D.getD 4 0] := by
    rw [show 5=4+1 by omega, take_succ_getD D 4 (by omega), entry4]
    rfl
  have entry6 : D.take 6=[1,2,0,4,D.getD 4 0,D.getD 5 0] := by
    rw [show 6=5+1 by omega, take_succ_getD D 5 (by omega), entry5]
    rfl
  have late := Terminal76ThreeFourSixth.caps_phase76_1204_three_four_sixth_cover
    width rows hc base hb hw (D.getD 4 0) (D.getD 5 0) dh entry6
  exact run_six_sixth_cover base width A B C D s run hw six sharp late.1 late.2

#print axioms caps_third11_eight_six_sixth_cover
end W20ScalarT240.Terminal73ElevenSixSixth
