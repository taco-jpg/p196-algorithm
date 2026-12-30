import P196.W20ScalarT240.Terminal73ElevenSixIncoming
import P196.W20ScalarT240.Terminal73ElevenSixFour
import P196.W20ScalarT240.Terminal73ElevenSixActual
import P196.W20ScalarT240.Terminal73MiddleThird

/-! Same actual incoming and outgoing rows remove sixth4 and retain the zero-sixth carry. -/
namespace W20ScalarT240.Terminal73ElevenSixRefined
open ColumnNormalization Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def RefinedSixthValues (a : Nat) : Prop :=
  a=0 ∨ a=2 ∨ a=3 ∨ a=5 ∨ a=7 ∨ a=8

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

theorem caps_third11_eight_six_incoming_constraints
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (six : (rows.getD (base+73) []).getD 4 0=6) :
    ((rows.getD (base+73) []).getD 5 0=0 →
      highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 6=1) ∧
    ((rows.getD (base+73) []).getD 5 0=4 →
      (rows.getD (base+73) []).getD 6 0≤13) := by
  let U := rows.getD (base+71) []
  let V := rows.getD (base+72) []
  let A := rows.getD (base+73) []
  let si := Terminal73WholeIncoming.actualState base U V A
  have run : Terminal73WholeIncoming.Run base width U V A si :=
    Terminal73WholeIncoming.caps_run width rows hc base hb (by omega)
  have middle := Terminal73MiddleThird.incoming_run_middle_adjacent
    base width U V A si run (by omega) (by omega) (by omega)
  have predecessor : V.getD 3 0=3 ∨ V.getD 3 0=12 := by
    have h := middle.1
    have z : A.getD 2 0=11 := hz
    omega
  constructor
  · intro zero
    exact Terminal73ElevenSixIncoming.incoming_run_six_zero_high
      base width U V A si run (by omega) predecessor four six zero
  · intro nextFour
    exact Terminal73ElevenSixIncoming.incoming_run_six_four_seventh_upper
      base width U V A si run hw predecessor four six nextFour

theorem caps_third11_eight_six_four_false
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (six : (rows.getD (base+73) []).getD 4 0=6)
    (nextFour : (rows.getD (base+73) []).getD 5 0=4) : False := by
  let A := rows.getD (base+73) []
  let B := rows.getD (base+74) []
  let C := rows.getD (base+75) []
  let D := rows.getD (base+76) []
  let s := actualState base A B C D
  have run : Run base width A B C D s := caps_run width rows hc base hb (by omega)
  have upper := (caps_third11_eight_six_incoming_constraints
    width rows hc base hb hw hz four six).2 nextFour
  have sharp := Terminal73ElevenEightFifth.caps_third11_eight_fifth_sharp
    width rows hc base hb (by omega) hz four
  have sel := Terminal73ElevenSixSixth.fifth_six_selection _ _ _ _ _ _ _ sharp six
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
    have h := take_succ_getD D 4 (by omega)
    rw [entry4] at h
    exact h
  have entry6 : D.take 6=[1,2,0,4,D.getD 4 0,D.getD 5 0] := by
    have h := take_succ_getD D 5 (by omega)
    rw [entry5] at h
    exact h
  have late := Terminal76ThreeFourSixth.caps_phase76_1204_three_four_sixth_cover
    width rows hc base hb (by omega) (D.getD 4 0) (D.getD 5 0) dh entry6
  exact Terminal73ElevenSixFour.run_six_four_false
    base width A B C D s run (by omega) six nextFour sharp late.1 late.2 upper

theorem caps_third11_eight_six_sixth_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (six : (rows.getD (base+73) []).getD 4 0=6) :
    RefinedSixthValues ((rows.getD (base+73) []).getD 5 0) ∧
    ((rows.getD (base+73) []).getD 5 0=0 →
      highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 6=1) := by
  have old := Terminal73ElevenSixSixth.caps_third11_eight_six_sixth_cover
    width rows hc base hb (by omega) hz four six
  have notFour : (rows.getD (base+73) []).getD 5 0≠4 := by
    intro nextFour
    exact caps_third11_eight_six_four_false width rows hc base hb hw hz four six nextFour
  have refined : RefinedSixthValues ((rows.getD (base+73) []).getD 5 0) := by
    unfold RefinedSixthValues
    unfold Terminal73ElevenSixSixth.SixthValues at old
    omega
  exact ⟨refined,(caps_third11_eight_six_incoming_constraints
    width rows hc base hb hw hz four six).1⟩

#print axioms caps_third11_eight_six_incoming_constraints
#print axioms caps_third11_eight_six_four_false
#print axioms caps_third11_eight_six_sixth_refined
end W20ScalarT240.Terminal73ElevenSixRefined
