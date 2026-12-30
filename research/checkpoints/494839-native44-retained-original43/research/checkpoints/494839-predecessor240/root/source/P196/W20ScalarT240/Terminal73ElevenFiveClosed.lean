import P196.W20ScalarT240.Terminal73ElevenFiveNine
import P196.W20ScalarT240.Terminal73ElevenFiveTenClosed
import P196.W20ScalarT240.Terminal73ElevenEightFourClosed
import P196.W20ScalarT240.Terminal76FifthOneThreeActual

/-! Complete actual fourth8/fifth5 exclusion via its exact surviving sixth9 tuple. -/
namespace W20ScalarT240.Terminal73ElevenFiveClosed
open Terminal73ElevenFiveSixth Terminal73ElevenFiveTenClosed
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

theorem caps_third11_eight_five_false
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (five : (rows.getD (base+73) []).getD 4 0=5) : False := by
  let A := rows.getD (base+73) []
  let B := rows.getD (base+74) []
  let C := rows.getD (base+75) []
  let D := rows.getD (base+76) []
  let s := Terminal73WholeSuffix.actualState base A B C D
  have run : Terminal73WholeSuffix.Run base width A B C D s :=
    Terminal73WholeSuffix.caps_run width rows hc base hb (by omega)
  have sharp := Terminal73ElevenEightFifth.caps_third11_eight_fifth_sharp
    width rows hc base hb (by omega) hz four
  have selected := fifth_five_selection _ _ _ _ _ _ _ sharp five
  have sixth := caps_third11_eight_five_sixth_nine width rows hc base hb hw hz four five
  have profile := caps_third11_eight_five_sixth_profile
    width rows hc base hb (by omega) hz four five
  have next := Terminal73ElevenFiveNine.run_five_nine_seventh
    base width A B C D s run (by omega) five selected.2.1 sixth.1 profile
  have d5 : D.getD 4 0=1 := selected.2.2.2.2
  have d6 : D.getD 5 0=3 := sixth.2.2.2.2.2.2.2
  have d7 : D.getD 6 0=18 := next.2.2.2.2.2.2
  have cut := Terminal73ElevenOneCut.caps_third11_three_eight_one_cut
    width rows hc base hb (by omega) hz (Or.inr four)
  have entry4 : D.take 4=[1,2,0,4] := cut.2
  have lenD : D.length=width := run.2.2.2.2.1
  have entry5 : D.take 5=[1,2,0,4,1] := by
    have h := take_succ_getD D 4 (by omega)
    rw [entry4,d5] at h
    exact h
  have entry6 : D.take 6=[1,2,0,4,1,3] := by
    have h := take_succ_getD D 5 (by omega)
    rw [entry5,d6] at h
    exact h
  have entry7 : D.take 7=[1,2,0,4,1,3,18] := by
    have h := take_succ_getD D 6 (by omega)
    rw [entry6,d7] at h
    exact h
  exact Terminal76FifthOneThree.caps_phase76_12041318_excluded
    width rows hc base hb (by omega) entry7

theorem caps_third11_eight_fifth_six_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8) :
    6≤(rows.getD (base+73) []).getD 4 0 ∧
    (rows.getD (base+73) []).getD 4 0≤8 := by
  have old := Terminal73ElevenOneCutFifth.caps_third11_three_eight_fifth
    width rows hc base hb (by omega) hz (Or.inr four)
  have range := old.2.2.2.2 four
  have lower := Terminal73ElevenEightFourClosed.caps_third11_fifth_five_nine
    width rows hc base hb (by omega) hz
  have notfive : (rows.getD (base+73) []).getD 4 0≠5 := by
    intro five
    exact caps_third11_eight_five_false width rows hc base hb hw hz four five
  omega

#print axioms caps_third11_eight_five_false
#print axioms caps_third11_eight_fifth_six_eight
end W20ScalarT240.Terminal73ElevenFiveClosed
