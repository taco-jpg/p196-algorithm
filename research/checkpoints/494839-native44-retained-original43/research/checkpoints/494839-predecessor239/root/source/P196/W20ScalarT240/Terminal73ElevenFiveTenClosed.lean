import P196.W20ScalarT240.Terminal73ElevenFiveTenIncoming
import P196.W20ScalarT240.Terminal73ElevenFiveTenOutgoing
import P196.W20ScalarT240.Terminal73ElevenFiveSixthActual
import P196.W20ScalarT240.Terminal76FifthOneSevenActual

/-! The same incoming and outgoing phase73 word excludes sixth10.
Width9 keeps the incoming eighth coefficient in an ordinary column. -/
namespace W20ScalarT240.Terminal73ElevenFiveTenClosed
open ColumnNormalization Terminal73ElevenFiveSixth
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

theorem caps_third11_eight_five_ten_false
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (five : (rows.getD (base+73) []).getD 4 0=5)
    (ten : (rows.getD (base+73) []).getD 5 0=10) : False := by
  let U := rows.getD (base+71) []
  let V := rows.getD (base+72) []
  let A := rows.getD (base+73) []
  let B := rows.getD (base+74) []
  let C := rows.getD (base+75) []
  let D := rows.getD (base+76) []
  let si := Terminal73WholeIncoming.actualState base U V A
  let so := Terminal73WholeSuffix.actualState base A B C D
  have hin : Terminal73WholeIncoming.Run base width U V A si :=
    Terminal73WholeIncoming.caps_run width rows hc base hb (by omega)
  have hout : Terminal73WholeSuffix.Run base width A B C D so :=
    Terminal73WholeSuffix.caps_run width rows hc base hb (by omega)
  have middle := Terminal73MiddleThird.incoming_run_middle_adjacent
    base width U V A si hin (by omega) (by omega) (by omega)
  have predecessor : V.getD 3 0=3 ∨ V.getD 3 0=12 := by
    have h := middle.1
    have z : A.getD 2 0=11 := hz
    omega
  have upper := Terminal73ElevenFiveTenIncoming.incoming_run_five_ten_later_upper
    base width U V A si hin hw predecessor four five ten
  have profile := caps_third11_eight_five_sixth_profile
    width rows hc base hb (by omega) hz four five
  have later := Terminal73ElevenFiveTenOutgoing.run_five_ten_seventh_two
    base width A B C D so hout (by omega) ten profile upper.1 upper.2
  have fifthProfile := Terminal73ElevenEightFifth.caps_third11_eight_fifth_sharp
    width rows hc base hb (by omega) hz four
  have selected := fifth_five_selection _ _ _ _ _ _ _ fifthProfile five
  have d5 : D.getD 4 0=1 := selected.2.2.2.2
  have cut := Terminal73ElevenOneCut.caps_third11_three_eight_one_cut
    width rows hc base hb (by omega) hz (Or.inr four)
  have entry4 : D.take 4=[1,2,0,4] := cut.2
  have lenD : D.length=width := hout.2.2.2.2.1
  have entry5 : D.take 5=[1,2,0,4,1] := by
    have h := take_succ_getD D 4 (by omega)
    rw [entry4,d5] at h
    exact h
  have entry6 : D.take 6=[1,2,0,4,1,7] := by
    have h := take_succ_getD D 5 (by omega)
    rw [entry5,later.1] at h
    exact h
  have entry7 : D.take 7=[1,2,0,4,1,7,2] := by
    have h := take_succ_getD D 6 (by omega)
    rw [entry6,later.2] at h
    exact h
  have forced := Terminal76FifthOneSeven.caps_phase76_120417_seventh_forced
    width rows hc base hb (by omega) 2 (Or.inl rfl) entry7
  omega

theorem caps_third11_eight_five_sixth_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (five : (rows.getD (base+73) []).getD 4 0=5) :
    (rows.getD (base+73) []).getD 5 0=9 ∧
    highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 6=1 ∧
    (rows.getD (base+74) []).getD 5 0=9 ∧
    highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 5=0 ∧
    highCarryAt (rows.getD (base+74) []) (scalarCarry (base+74)) 6=0 ∧
    (rows.getD (base+75) []).getD 5 0=1 ∧
    highCarryAt (rows.getD (base+75) []) (scalarCarry (base+75)) 6=0 ∧
    (rows.getD (base+76) []).getD 5 0=3 := by
  have profile := caps_third11_eight_five_sixth_profile
    width rows hc base hb (by omega) hz four five
  unfold FiveSixthProfile at profile
  rcases profile with nine | ten
  · exact nine
  · exact False.elim (caps_third11_eight_five_ten_false
      width rows hc base hb hw hz four five ten.1)

#print axioms caps_third11_eight_five_ten_false
#print axioms caps_third11_eight_five_sixth_nine
end W20ScalarT240.Terminal73ElevenFiveTenClosed
